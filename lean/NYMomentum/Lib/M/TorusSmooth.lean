module

public import NYMomentum.Lib.G.TwoParticle
public import NYMomentum.Lib.C.GaussSum
public import NYMomentum.Lib.D.Analytic
public import Mathlib.Analysis.PSeries

/-!
# Fourier series of smooth functions on the configuration torus

The Fourier coefficients of a smooth function decay faster than any power. Hence multiplication by a
smooth function acts on Fourier coefficients as a convolution with an absolutely summable, rapidly
decaying sequence.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

theorem memLp_test (V : Test d L n) : MemLp V.1 2 (volume : Measure (Config d L n)) :=
  (G.continuous_of_mem_test V.2).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Fourier coefficients of a smooth function are bounded. -/
theorem norm_cfL_le (V : Test d L n) (K : Fin n → Mode d) :
    ‖G.cfL K V‖ ≤ ‖(memLp_test V).toLp‖ := by
  rw [← G.coeff_eq_cfL (memLp_test V).coeFn_toLp K, ← C.inner_planeBasis]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(C.planeBasis d L n).orthonormal.1 K, one_mul]

omit [Fact (0 < L)] in
theorem norm_sq_momentum_eq_sqMom (K : Fin n → Mode d) :
    ∑ j, ‖momentum L (K j)‖ ^ 2 = C.sqMom L K := by
  unfold C.sqMom
  exact Finset.sum_congr rfl fun j _ => EuclideanSpace.real_norm_sq_eq _

/-- **Rapid decay** of the Fourier coefficients of a smooth function. -/
theorem exists_decay (V : Test d L n) (N : ℕ) :
    ∃ B : ℝ, ∀ K, (1 + C.sqMom L K) ^ N * ‖G.cfL K V‖ ≤ B := by
  have h (N : ℕ) (K : Fin n → Mode d) : G.cfL K ((G.symbolOp 1 1 0)^[N] V) =
      (((1 + C.sqMom L K) ^ N : ℝ) : ℂ) * G.cfL K V := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Function.iterate_succ_apply', G.cfL_symbolOp, ih, norm_sq_momentum_eq_sqMom]
      simp only [inner_zero_left, Finset.sum_const_zero, add_zero, one_mul]
      rw [← mul_assoc, ← Complex.ofReal_mul, pow_succ', add_comm (1 : ℝ)]
  refine ⟨_, fun K => (le_of_eq ?_).trans (norm_cfL_le ((G.symbolOp 1 1 0)^[N] V) K)⟩
  rw [h, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (by linarith [C.sqMom_nonneg (L := L) K]) _)]

/-- A power of `1 + |K|²` is summable over the momentum lattice. -/
theorem summable_inv_pow_sqMom :
    Summable fun K : Fin n → Mode d => ((1 + C.sqMom L K) ^ (n * d))⁻¹ := by
  have hL : (0 : ℝ) < L := Fact.out
  set c : ℝ := 2 * Real.pi / L with hc
  have hc0 : 0 < c := by positivity
  have h1 : Summable fun k : ℤ => (1 + (c * k) ^ 2)⁻¹ := by
    refine Summable.of_norm_bounded_eventually
      ((Real.summable_one_div_int_pow (p := 2)).2 one_lt_two |>.mul_left (c ^ 2)⁻¹) ?_
    refine (Set.finite_singleton (0 : ℤ)).subset fun k hk => ?_
    by_contra h0
    refine hk ?_
    have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 h0
    change ‖(1 + (c * k) ^ 2)⁻¹‖ ≤ (c ^ 2)⁻¹ * (1 / (k : ℝ) ^ 2)
    rw [Real.norm_of_nonneg (by positivity), one_div, ← mul_inv, ← mul_pow]
    have : 0 < (c * k) ^ 2 := by positivity
    exact inv_anti₀ this (by linarith)
  have h2 := D.summable_fin_prod (m := n) (fun a => Finset.prod_nonneg fun i _ => by positivity)
    (D.summable_fin_prod (m := d) (fun k : ℤ => by positivity) h1)
  refine h2.of_nonneg_of_le (fun K => ?_) fun K => ?_
  · have := C.sqMom_nonneg (L := L) K
    positivity
  · simp only [Finset.prod_inv_distrib]
    refine inv_anti₀ (Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => by positivity) ?_
    calc ∏ j, ∏ i, (1 + (c * (K j i : ℝ)) ^ 2)
        ≤ ∏ _j : Fin n, ∏ _i : Fin d, (1 + C.sqMom L K) := by
          refine Finset.prod_le_prod₀ (fun j _ => Finset.prod_nonneg fun i _ => by positivity)
            fun j _ => Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
          have h3 := C.sq_le_sqMom (L := L) K j i
          exact add_le_add le_rfl h3
      _ = (1 + C.sqMom L K) ^ (n * d) := by
          simp [Finset.prod_const, ← pow_mul, mul_comm]

/-- The Fourier coefficients of a smooth function are summable with every polynomial weight. -/
theorem summable_weight_cfL (V : Test d L n) (s : ℕ) :
    Summable fun K => (1 + C.sqMom L K) ^ s * ‖G.cfL K V‖ := by
  obtain ⟨B, hB⟩ := exists_decay V (s + n * d)
  refine (summable_inv_pow_sqMom (d := d) (L := L) (n := n)).mul_left B |>.of_nonneg_of_le
    (fun K => ?_) fun K => ?_
  · have := C.sqMom_nonneg (L := L) K
    positivity
  · have h0 : 0 < (1 + C.sqMom L K) ^ (n * d) := by
      have := C.sqMom_nonneg (L := L) K
      positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h0]
    refine (le_of_eq ?_).trans (hB K)
    rw [pow_add]; ring

/-- The normalization of the plane waves. -/
noncomputable def pwn (d : ℕ) (L : ℝ) (n : ℕ) : ℝ := L ^ (-(n * d : ℝ) / 2)

theorem pwn_pos : 0 < pwn d L n := Real.rpow_pos_of_pos Fact.out _

/-- The plane wave as a continuous function. -/
@[expose] noncomputable def pwC (L : ℝ) (K : Fin n → Mode d) : C(Config d L n, ℂ) where
  toFun := planeWave L K
  continuous_toFun := by
    unfold planeWave
    fun_prop

omit [Fact (0 < L)] in
theorem pwC_apply (K : Fin n → Mode d) (X : Config d L n) : pwC L K X = planeWave L K X := rfl

theorem norm_planeWave_le (K : Fin n → Mode d) (X : Config d L n) :
    ‖planeWave L K X‖ ≤ pwn d L n := by
  rw [planeWave, norm_mul, norm_prod, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Fact.out : (0 : ℝ) < L).le _)]
  refine mul_le_of_le_one_right pwn_pos.le (le_of_eq ?_)
  refine Finset.prod_eq_one fun j _ => ?_
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ => Circle.norm_coe _

theorem norm_pwC_le (K : Fin n → Mode d) : ‖pwC L K‖ ≤ pwn d L n :=
  (ContinuousMap.norm_le _ pwn_pos.le).2 (norm_planeWave_le K)

omit [Fact (0 < L)] in
theorem conj_planeWave_mul (K Q : Fin n → Mode d) (X : Config d L n) :
    conj (planeWave L K X) * planeWave L Q X =
      (pwn d L n : ℂ) * conj (planeWave L (K - Q) X) := by
  simp only [planeWave, map_mul, map_prod, Complex.conj_ofReal, pwn]
  have h : ∏ j, ∏ i, conj ((AddCircle.fourier ((K - Q) j i) (X j i) : ℂ)) =
      (∏ j, ∏ i, conj ((AddCircle.fourier (K j i) (X j i) : ℂ))) *
        ∏ j, ∏ i, (AddCircle.fourier (Q j i) (X j i) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.sub_apply, Pi.sub_apply, sub_eq_add_neg, AddCircle.fourier_add, AddCircle.fourier_neg,
      map_mul, Complex.conj_conj]
  rw [h]
  ring

/-- A smooth function is the sum of its Fourier series. -/
theorem hasSum_planeWave (V : Test d L n) (X : Config d L n) :
    HasSum (fun Q => G.cfL Q V * planeWave L Q X) (V.1 X) := by
  have : BorelSpace (Config d L n) := Pi.borelSpace
  have hsum : Summable fun Q => G.cfL Q V • pwC L Q := by
    refine Summable.of_norm_bounded (((summable_weight_cfL V 0).congr fun K => by
      rw [pow_zero, one_mul]).mul_right (pwn d L n)) fun K => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_pwC_le K) (norm_nonneg _)
  set F : C(Config d L n, ℂ) := ∑' Q, G.cfL Q V • pwC L Q with hF
  set T : C(Config d L n, ℂ) →L[ℂ] L2 d L n :=
    ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (Config d L n)) ℂ with hT
  have hbasis : ∀ K, T (pwC L K) = C.planeBasis d L n K := by
    intro K
    refine Lp.ext ?_
    refine (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (pwC L K)).trans ?_
    exact (C.coeFn_planeBasis K).symm
  have h1 : HasSum (fun K => G.cfL K V • C.planeBasis d L n K) (T F) := by
    have h2 := T.hasSum hsum.hasSum
    simp only [map_smul, hbasis] at h2
    exact h2
  have h3 : HasSum (fun K => G.cfL K V • C.planeBasis d L n K) (memLp_test V).toLp := by
    have h4 := (C.planeBasis d L n).hasSum_repr (memLp_test V).toLp
    simpa only [C.repr_planeBasis, G.coeff_eq_cfL (memLp_test V).coeFn_toLp] using h4
  have h5 : T F = (memLp_test V).toLp := h1.unique h3
  have h6 : (F : Config d L n → ℂ) =ᵐ[volume] V.1 := by
    refine (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume F).symm.trans ?_
    change (T F : Config d L n → ℂ) =ᵐ[volume] _
    rw [h5]
    exact (memLp_test V).coeFn_toLp
  have h7 : (F : Config d L n → ℂ) = V.1 :=
    (Continuous.ae_eq_iff_eq volume F.continuous (G.continuous_of_mem_test V.2)).1 h6
  rw [← h7]
  have h8 := ((ContinuousMap.evalCLM ℂ X : C(Config d L n, ℂ) →L[ℂ] ℂ)).hasSum hsum.hasSum
  exact h8

/-- **Multiplication by a smooth function is a convolution** of Fourier coefficients. -/
theorem hasSum_coeff_mul (V : Test d L n) {ψ u : L2 d L n}
    (hu : (u : Config d L n → ℂ) =ᵐ[volume] fun X => V.1 X * ψ X) (K : Fin n → Mode d) :
    HasSum (fun Q => ((pwn d L n : ℂ) * G.cfL Q V) * coeff ψ (K - Q)) (coeff u K) := by
  have hψ : Integrable (fun X => ψ X) (volume : Measure (Config d L n)) :=
    (Lp.memLp ψ).integrable one_le_two
  have hpw := norm_planeWave_le (d := d) (L := L) (n := n)
  set F : (Fin n → Mode d) → Config d L n → ℂ := fun Q X =>
    ((pwn d L n : ℂ) * G.cfL Q V) * (conj (planeWave L (K - Q) X) * ψ X) with hF
  have hi (Q : Fin n → Mode d) : Integrable (F Q) volume := by
    refine Integrable.const_mul ?_ _
    refine hψ.bdd_mul (c := pwn d L n)
      (Complex.continuous_conj.comp (pwC L (K - Q)).continuous :
        Continuous fun X => conj (planeWave L (K - Q) X)).aestronglyMeasurable
      (ae_of_all _ fun X => ?_)
    rw [RCLike.norm_conj]
    exact hpw _ X
  have hs : Summable fun Q => ∫ X, ‖F Q X‖ := by
    refine (((summable_weight_cfL V 0).congr fun K => by rw [pow_zero, one_mul]).mul_right
      (pwn d L n * (pwn d L n * ∫ X, ‖ψ X‖))).of_nonneg_of_le
      (fun Q => integral_nonneg fun X => norm_nonneg _) fun Q => ?_
    calc ∫ X, ‖F Q X‖ ≤ ∫ X, pwn d L n * ‖G.cfL Q V‖ * (pwn d L n * ‖ψ X‖) := by
          refine integral_mono (hi Q).norm ((hψ.norm.const_mul _).const_mul _) fun X => ?_
          simp only [hF, norm_mul, RCLike.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (pwn_pos (d := d) (L := L) (n := n)).le]
          have := pwn_pos (d := d) (L := L) (n := n)
          gcongr
          exact hpw _ X
      _ = _ := by rw [integral_const_mul, integral_const_mul]; ring
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have h1 : ∫ X, ∑' Q, F Q X = coeff u K := by
    rw [coeff]
    refine integral_congr_ae ?_
    filter_upwards [hu] with X hX
    rw [hX]
    have h2 := ((hasSum_planeWave V X).mul_left (conj (planeWave L K X))).mul_right (ψ X)
    rw [← mul_assoc, ← h2.tsum_eq]
    refine tsum_congr fun Q => ?_
    have h3 := conj_planeWave_mul (L := L) K Q X
    simp only [hF]
    linear_combination (-(G.cfL Q V * ψ X)) * h3
  rw [h1] at h
  refine h.congr_fun fun Q => ?_
  rw [integral_const_mul]
  rfl

end NYMomentum.M

end
