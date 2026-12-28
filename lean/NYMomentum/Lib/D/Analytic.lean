module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import NYMomentum.Defs.IsAnalytic
public import NYMomentum.Defs.Momentum
public import NYMomentum.Lib.C.PlaneWaveBasis
public import NYMomentum.Lib.D.Box

/-!
# Exponential decay of Fourier coefficients gives analyticity

The proof of `l:analytic`: exponentially weighted square summability of the Fourier
coefficients gives exponentially weighted summability, so that the Fourier series converges
normally on a complex strip.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

public section

namespace NYMomentum.D

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- A finite product of a nonnegative summable family is summable. -/
theorem summable_fin_prod {α : Type*} {m : ℕ} {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a)
    (hf : Summable f) : Summable fun k : Fin m → α => ∏ i, f (k i) := by
  classical
  refine summable_of_sum_le (c := (∑' a, f a) ^ m)
    (fun k => Finset.prod_nonneg fun i _ => hf0 _) fun s => ?_
  set t : Fin m → Finset α := fun i => s.image fun k => k i with ht
  have hsub : s ⊆ Fintype.piFinset t := fun k hk =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem (fun k => k i) hk
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
    Finset.prod_nonneg fun i _ => hf0 _).trans ?_
  rw [← Finset.prod_univ_sum t fun _ => f]
  calc ∏ i, ∑ a ∈ t i, f a ≤ ∏ _i : Fin m, ∑' a, f a :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun a _ => hf0 a)
          fun i _ => hf.sum_le_tsum _ fun a _ => hf0 a
    _ = (∑' a, f a) ^ m := by simp

/-- Exponential decay in the absolute value is summable over `ℤ`. -/
theorem summable_exp_neg_mul_abs {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℤ => Real.exp (-t * |(m : ℝ)|) := by
  have h : Summable fun m : ℕ => Real.exp (-t) ^ m :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
  have h' : ∀ m : ℕ, Real.exp (-t * (m : ℝ)) = Real.exp (-t) ^ m := by
    intro m
    rw [← Real.exp_natCast_mul, mul_comm]
  refine Summable.of_nat_of_neg (h.congr fun m => ?_) (h.congr fun m => ?_)
  · rw [← h']
    simp
  · rw [← h']
    simp

/-- The components of the momentum are bounded by `d` times its norm in total. -/
theorem sum_abs_momentum_le (L : ℝ) (k : Mode d) :
    ∑ i, |momentum L k i| ≤ d * ‖momentum L k‖ := by
  have h : ∀ i, |momentum L k i| ≤ ‖momentum L k‖ := fun i =>
    (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (momentum L k) i)
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  simp

/-- Exponential decay in the sum of the momenta is summable over the lattice. -/
theorem summable_exp_neg_sum_momentum {s : ℝ} (hs : 0 < s) :
    Summable fun K : Fin n → Mode d => Real.exp (-s * ∑ j, ‖momentum L (K j)‖) := by
  have hL : 0 < L := Fact.out
  set t : ℝ := s / (d + 1) * (2 * Real.pi / L) with htdef
  have ht : 0 < t := by
    have := Real.pi_pos
    positivity
  have h1 := summable_fin_prod (m := d) (fun _ => (Real.exp_pos _).le) (summable_exp_neg_mul_abs ht)
  have h2 := summable_fin_prod (m := n)
    (f := fun k : Mode d => ∏ i, Real.exp (-t * |(k i : ℝ)|))
    (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) h1
  refine h2.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun K => ?_
  simp only [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h3 : ∀ i, -t * |(K j i : ℝ)| = -(s / (d + 1)) * |momentum L (K j) i| := by
    intro i
    have h4 : momentum L (K j) i = 2 * Real.pi / L * (K j i : ℝ) := rfl
    have h5 : 0 ≤ 2 * Real.pi / L := by
      have := Real.pi_pos
      positivity
    rw [h4, abs_mul, abs_of_nonneg h5, htdef]
    ring
  rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum, neg_mul, neg_mul, neg_le_neg_iff]
  have h6 := sum_abs_momentum_le L (K j)
  have h7 : (d : ℝ) * ‖momentum L (K j)‖ ≤ (d + 1) * ‖momentum L (K j)‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (h6.trans h7) (by positivity)).trans_eq ?_
  field_simp

/-- Weighted square summability of the coefficients gives exponentially weighted summability. -/
theorem summable_exp_mul_norm_of_weighted (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    {c : (Fin n → Mode d) → ℂ}
    (h : Summable fun K => (∑ j, Real.exp (a * ‖momentum L (K j)‖)) * ‖c K‖ ^ 2) :
    Summable fun K => Real.exp (a / (4 * n) * ∑ j, ‖momentum L (K j)‖) * ‖c K‖ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := summable_exp_neg_sum_momentum (d := d) (L := L) (n := n)
    (s := a / (2 * n)) (by positivity)
  refine Summable.of_nonneg_of_le (fun K => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (fun K => ?_) ((h.add h2).div_const 2)
  set S : ℝ := ∑ j, ‖momentum L (K j)‖ with hS
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖momentum L (K j)‖) Finset.univ_nonempty
  have hSmax : S ≤ n * ‖momentum L (K j₀)‖ := by
    refine (Finset.sum_le_sum hj₀).trans_eq ?_
    simp
  have h3 : Real.exp (a / n * S) ≤ ∑ j, Real.exp (a * ‖momentum L (K j)‖) := by
    refine le_trans (Real.exp_le_exp.2 ?_) (Finset.single_le_sum
      (f := fun j => Real.exp (a * ‖momentum L (K j)‖)) (fun j _ => (Real.exp_pos _).le)
      (Finset.mem_univ j₀))
    refine (mul_le_mul_of_nonneg_left hSmax (by positivity)).trans_eq ?_
    field_simp
  set u : ℝ := Real.exp (a / (2 * n) * S) * ‖c K‖ with hu
  set v : ℝ := Real.exp (-(a / (4 * n)) * S) with hv
  have h4 : Real.exp (a / (4 * n) * S) * ‖c K‖ = u * v := by
    rw [hu, hv, mul_right_comm, ← Real.exp_add]
    congr 2
    ring
  have h5 : u ^ 2 = Real.exp (a / n * S) * ‖c K‖ ^ 2 := by
    rw [hu, mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have h6 : v ^ 2 = Real.exp (-(a / (2 * n)) * S) := by
    rw [hv, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h7 := two_mul_le_add_sq u v
  have h8 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖c K‖)
  rw [h4]
  linarith

omit [Fact (0 < L)] in
/-- A normally convergent exponential series with momenta as frequencies is analytic on
`ℝⁿᵈ`. -/
theorem analyticOnNhd_tsum_exp {c : (Fin n → Mode d) → ℂ} {r : ℝ} (hr : 0 < r)
    (h : Summable fun K => Real.exp (r * ∑ j, ‖momentum L (K j)‖) * ‖c K‖) :
    AnalyticOnNhd ℝ (fun x : Fin n → Fin d → ℝ => ∑' K : Fin n → Mode d,
      c K * Complex.exp (∑ j, ∑ i, Complex.I * (momentum L (K j) i : ℂ) * (x j i : ℂ)))
      Set.univ := by
  set r' : ℝ := r / (d + 1) with hr'def
  have hr' : 0 < r' := by positivity
  set U : Set (Fin n → Fin d → ℂ) := ⋂ j, ⋂ i, {z | |(z j i).im| < r'} with hU
  have hcoord : ∀ (j : Fin n) (i : Fin d), Continuous fun z : Fin n → Fin d → ℂ => z j i :=
    fun j i => (continuous_apply i).comp (continuous_apply j)
  have hUo : IsOpen U := isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp (hcoord j i))) continuous_const
  have hΦ : AnalyticOnNhd ℂ (fun z : Fin n → Fin d → ℂ => ∑' K : Fin n → Mode d,
      c K * Complex.exp (∑ j, ∑ i, Complex.I * (momentum L (K j) i : ℂ) * z j i)) U := by
    refine TauCeti.analyticOnNhd_tsum_of_summable_norm_of_finiteDimensional h
      (fun K => ?_) hUo fun K z hz => ?_
    · have hd : Differentiable ℂ fun z : Fin n → Fin d → ℂ =>
          c K * Complex.exp (∑ j, ∑ i, Complex.I * (momentum L (K j) i : ℂ) * z j i) := by
        have h1 : ∀ (j : Fin n) (i : Fin d),
            Differentiable ℂ fun z : Fin n → Fin d → ℂ => z j i :=
          fun j i => differentiable_pi.1 (differentiable_pi.1 differentiable_id j) i
        fun_prop
      exact hd.differentiableOn
    · rw [norm_mul, Complex.norm_exp, mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Complex.re_sum]
      have h1 : ∀ i, (Complex.I * (momentum L (K j) i : ℂ) * z j i).re
          ≤ |momentum L (K j) i| * r' := by
        intro i
        have h2 : (Complex.I * (momentum L (K j) i : ℂ) * z j i).re
            = -(momentum L (K j) i * (z j i).im) := by
          simp [Complex.mul_re, Complex.mul_im]
        have h3 : |(z j i).im| < r' := Set.mem_iInter.1 (Set.mem_iInter.1 hz j) i
        rw [h2]
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h3.le (abs_nonneg _)
      refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (sum_abs_momentum_le L (K j)) hr'.le).trans ?_
      have h4 : (d : ℝ) * r' ≤ r := by
        rw [hr'def, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      calc (d : ℝ) * ‖momentum L (K j)‖ * r' = (d * r') * ‖momentum L (K j)‖ := by ring
        _ ≤ r * ‖momentum L (K j)‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  intro x _
  set e : (Fin n → Fin d → ℝ) →L[ℝ] (Fin n → Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun i =>
      Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin d → ℝ) j)) with he
  have hex : e x ∈ U := by
    refine Set.mem_iInter.2 fun j => Set.mem_iInter.2 fun i => ?_
    have h1 : e x j i = (x j i : ℂ) := rfl
    change |(e x j i).im| < r'
    rw [h1, Complex.ofReal_im, abs_zero]
    exact hr'
  exact ((hΦ (e x) hex).restrictScalars (𝕜 := ℝ)).comp (e.analyticAt x)

/-- The normalized plane wave as a continuous function. -/
noncomputable def planeWaveC (L : ℝ) [Fact (0 < L)] (K : Fin n → Mode d) : C(Config d L n, ℂ) where
  toFun := planeWave L K
  continuous_toFun := by
    unfold planeWave
    fun_prop

/-- The plane wave is bounded by its normalization. -/
theorem norm_planeWaveC_le (K : Fin n → Mode d) :
    ‖planeWaveC L K‖ ≤ ‖((L ^ (-(n * d : ℝ) / 2) : ℝ) : ℂ)‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun X => ?_
  change ‖planeWave L K X‖ ≤ _
  rw [planeWave, norm_mul, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (le_of_eq ?_)
  refine Finset.prod_eq_one fun j _ => ?_
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ => Circle.norm_coe _

omit [Fact (0 < L)] in
/-- The plane wave at a real point is an exponential with the momenta as frequencies. -/
theorem planeWave_cover (K : Fin n → Mode d) (x : Fin n → Fin d → ℝ) :
    planeWave L K (cover d L n x) = ((L ^ (-(n * d : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (∑ j, ∑ i, Complex.I * (momentum L (K j) i : ℂ) * (x j i : ℂ)) := by
  unfold planeWave cover
  simp only [Complex.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  rw [AddCircle.fourier_coe_apply]
  congr 1
  have h : momentum L (K j) i = 2 * Real.pi / L * (K j i : ℝ) := rfl
  rw [h]
  push_cast
  ring

/-- `l:analytic` in terms of the Fourier coefficients. -/
theorem exists_isAnalytic_of_weighted (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (ψ : L2 d L n)
    (h : Summable fun K => (∑ j, Real.exp (a * ‖momentum L (K j)‖)) * ‖coeff ψ K‖ ^ 2) :
    ∃ f : Config d L n → ℂ, IsAnalytic f ∧ (ψ : Config d L n → ℂ) =ᵐ[volume] f := by
  have : BorelSpace (Config d L n) := Pi.borelSpace
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set r : ℝ := a / (4 * n) with hrdef
  have hr : 0 < r := by positivity
  have hw := summable_exp_mul_norm_of_weighted hn ha h
  have hc : Summable fun K => ‖coeff ψ K‖ := by
    refine hw.of_nonneg_of_le (fun _ => norm_nonneg _) fun K => ?_
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
    exact mul_nonneg hr.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  set N : ℂ := ((L ^ (-(n * d : ℝ) / 2) : ℝ) : ℂ) with hN
  have hsum : Summable fun K => coeff ψ K • planeWaveC L K := by
    refine Summable.of_norm_bounded (hc.mul_right ‖N‖) fun K => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_planeWaveC_le K) (norm_nonneg _)
  set F : C(Config d L n, ℂ) := ∑' K, coeff ψ K • planeWaveC L K with hF
  refine ⟨F, ?_, ?_⟩
  · have hlift : lift (F : Config d L n → ℂ) = fun x : Fin n → Fin d → ℝ =>
        ∑' K : Fin n → Mode d, (coeff ψ K * N) *
          Complex.exp (∑ j, ∑ i, Complex.I * (momentum L (K j) i : ℂ) * (x j i : ℂ)) := by
      funext x
      rw [lift_eq_comp_cover, Function.comp_apply, hF, tsum_apply hsum]
      refine tsum_congr fun K => ?_
      change coeff ψ K * planeWave L K (cover d L n x) = _
      rw [planeWave_cover, mul_assoc]
    unfold IsAnalytic
    rw [hlift]
    refine analyticOnNhd_tsum_exp hr ((hw.mul_right ‖N‖).congr fun K => ?_)
    rw [norm_mul, mul_assoc]
  · set T : C(Config d L n, ℂ) →L[ℂ] L2 d L n :=
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (Config d L n)) ℂ with hT
    have hbasis : ∀ K, T (planeWaveC L K) = NYMomentum.C.planeBasis d L n K := by
      intro K
      refine Lp.ext ?_
      refine (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (planeWaveC L K)).trans ?_
      exact (NYMomentum.C.coeFn_planeBasis K).symm
    have h1 : HasSum (fun K => coeff ψ K • NYMomentum.C.planeBasis d L n K) (T F) := by
      have h2 := T.hasSum hsum.hasSum
      simp only [map_smul, hbasis] at h2
      exact h2
    have h3 : HasSum (fun K => coeff ψ K • NYMomentum.C.planeBasis d L n K) ψ := by
      have h4 := (NYMomentum.C.planeBasis d L n).hasSum_repr ψ
      simpa only [NYMomentum.C.repr_planeBasis] using h4
    have h5 : T F = ψ := h1.unique h3
    rw [← h5]
    exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume F

end NYMomentum.D

end
