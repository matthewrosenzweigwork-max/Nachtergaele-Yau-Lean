module

public import NYMomentum.Lib.H.Cube
public import NYMomentum.Lib.H.Weak
public import NYMomentum.Lib.D.Analytic
public import NYMomentum.Lib.G.Push
public import Mathlib.Analysis.PSeries

/-!
# From Fourier coefficients to uniform bounds after averaging

(tex 1190-1204) If the Fourier coefficients of a continuous function are at most `ε (1 + T(P))`,
then its average over the cube of scale `σ` is at most `C ε σ^{-4nd}` uniformly.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The normalization of the plane waves. -/
@[expose] noncomputable def pwc (d : ℕ) (L : ℝ) (n : ℕ) : ℝ := L ^ (-(n * d : ℝ) / 2)

theorem pwc_pos : 0 < pwc d L n := Real.rpow_pos_of_pos Fact.out _

/-- The plane wave as a continuous function. -/
@[expose] noncomputable def pwC (L : ℝ) (K : Fin n → Mode d) : C(Config d L n, ℂ) where
  toFun := planeWave L K
  continuous_toFun := by
    unfold planeWave
    fun_prop

theorem norm_planeWave (K : Fin n → Mode d) (X : Config d L n) :
    ‖planeWave L K X‖ = pwc d L n := by
  have h : ∏ j, ∏ i, ‖(AddCircle.fourier (K j i) (X j i) : ℂ)‖ = 1 :=
    Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun i _ => Circle.norm_coe _
  rw [planeWave, norm_mul, norm_prod]
  simp only [norm_prod]
  rw [h, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Fact.out : 0 < L).le _)]
  rfl

/-- A continuous function is bounded by the sum of its Fourier coefficients. -/
theorem norm_le_of_summable_coeff {f : Config d L n → ℂ} (hf : Continuous f) {ψ : L2 d L n}
    (hψ : (ψ : Config d L n → ℂ) =ᵐ[volume] f) {b : (Fin n → Mode d) → ℝ}
    (hb : ∀ K, ‖coeff ψ K‖ ≤ b K) (hs : Summable b) (X : Config d L n) :
    ‖f X‖ ≤ pwc d L n * ∑' K, b K := by
  set T : C(Config d L n, ℂ) →L[ℂ] L2 d L n :=
    ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (Config d L n)) ℂ with hT
  have hpw (K : Fin n → Mode d) : ‖pwC L K‖ ≤ pwc d L n := by
    exact (ContinuousMap.norm_le _ (pwc_pos (d := d) (L := L) (n := n)).le).2 fun X =>
      (norm_planeWave K X).le
  have hterm (K) : ‖coeff ψ K • pwC L K‖ ≤ b K * pwc d L n := by
    rw [norm_smul]
    exact mul_le_mul (hb K) (hpw K) (norm_nonneg _) ((norm_nonneg _).trans (hb K))
  have hsum : Summable fun K => coeff ψ K • pwC L K :=
    Summable.of_norm_bounded (hs.mul_right _) hterm
  set F : C(Config d L n, ℂ) := ∑' K, coeff ψ K • pwC L K with hF
  have hbasis : ∀ K, T (pwC L K) = C.planeBasis d L n K := by
    intro K
    refine Lp.ext ?_
    refine (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (pwC L K)).trans ?_
    exact (C.coeFn_planeBasis K).symm
  have h1 : HasSum (fun K => coeff ψ K • C.planeBasis d L n K) (T F) := by
    have h2 := T.hasSum hsum.hasSum
    simp only [map_smul, hbasis] at h2
    exact h2
  have h3 : HasSum (fun K => coeff ψ K • C.planeBasis d L n K) ψ := by
    have h4 := (C.planeBasis d L n).hasSum_repr ψ
    simpa only [C.repr_planeBasis] using h4
  have h5 : T F = ψ := h1.unique h3
  have h6 : (F : Config d L n → ℂ) =ᵐ[volume] f := by
    refine (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume F).symm.trans ?_
    change (T F : Config d L n → ℂ) =ᵐ[volume] f
    rw [h5]; exact hψ
  have h7 : (F : Config d L n → ℂ) = f := (F.continuous.ae_eq_iff_eq volume hf).1 h6
  rw [← h7]
  refine (F.norm_coe_le_norm X).trans ?_
  rw [mul_comm, ← tsum_mul_right]
  exact tsum_of_norm_bounded (hs.mul_right _).hasSum hterm

omit [Fact (0 < L)] in
/-- The shift of a configuration by a real vector acts on plane waves by a character. -/
theorem planeWave_add_cover (K : Fin n → Mode d) (X : Config d L n) (y : Fin n → Fin d → ℝ) :
    planeWave L K (X + D.cover d L n y) =
      planeWave L K X * Complex.exp (∑ j, ∑ i, Complex.I * (momentum L (K j) i : ℂ) * (y j i : ℂ)) := by
  obtain ⟨x, rfl⟩ := (D.isOpenQuotientMap_cover d L n).surjective X
  have h : D.cover d L n x + D.cover d L n y = D.cover d L n (x + y) := by
    funext j i; exact (AddCircle.coe_add L _ _).symm
  rw [h, D.planeWave_cover, D.planeWave_cover, mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

/-- The average over the shifts at scale `σ`. -/
@[expose] noncomputable def avg (σ : ℝ) (g : Config d L n → ℂ) (X : Config d L n) : ℂ :=
  ∫ s : Cube n d, g (X - D.cover d L n (sh σ s))

omit [Fact (0 < L)] in
theorem continuous_shift (σ : ℝ) :
    Continuous fun p : Config d L n × Cube n d => p.1 - D.cover d L n (sh σ p.2) :=
  continuous_fst.sub (D.continuous_cover.comp ((continuous_sh σ).comp continuous_snd))

theorem continuous_avg (σ : ℝ) {g : Config d L n → ℂ} (hg : Continuous g) :
    Continuous (avg σ g) := by
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Cube n d)))
    (f := fun (X : Config d L n) (s : Cube n d) => g (X - D.cover d L n (sh σ s)))
    (hg.comp (continuous_shift σ)) isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

/-- The Fourier integral of an average. -/
theorem integral_conj_planeWave_avg (σ : ℝ) {g : Config d L n → ℂ} (hg : Continuous g)
    (K : Fin n → Mode d) :
    ∫ X, conj (planeWave L K X) * avg σ g X =
      (∫ s : Cube n d, Complex.exp (-∑ j, ∑ i, Complex.I * (momentum L (K j) i : ℂ) *
        (sh σ s j i : ℂ))) * ∫ X, conj (planeWave L K X) * g X := by
  have hpw : Continuous (planeWave L K : Config d L n → ℂ) := (pwC L K).continuous
  have hc : Continuous fun p : Config d L n × Cube n d =>
      conj (planeWave L K p.1) * g (p.1 - D.cover d L n (sh σ p.2)) :=
    (Complex.continuous_conj.comp (hpw.comp continuous_fst)).mul (hg.comp (continuous_shift σ))
  have hi : Integrable (Function.uncurry fun (X : Config d L n) (s : Cube n d) =>
      conj (planeWave L K X) * g (X - D.cover d L n (sh σ s))) (volume.prod volume) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ X, conj (planeWave L K X) * avg σ g X
      = ∫ X, ∫ s : Cube n d, conj (planeWave L K X) * g (X - D.cover d L n (sh σ s)) := by
        refine integral_congr_ae (Eventually.of_forall fun X => ?_)
        simp only [avg]
        rw [← integral_const_mul]
    _ = ∫ s : Cube n d, ∫ X, conj (planeWave L K X) * g (X - D.cover d L n (sh σ s)) :=
        integral_integral_swap hi
    _ = ∫ s : Cube n d, Complex.exp (-∑ j, ∑ i, Complex.I * (momentum L (K j) i : ℂ) *
        (sh σ s j i : ℂ)) * ∫ X, conj (planeWave L K X) * g X := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        dsimp only
        rw [← integral_add_right_eq_self _ (D.cover d L n (sh σ s)), ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun X => ?_)
        dsimp only
        rw [add_sub_cancel_right, planeWave_add_cover, map_mul, ← Complex.exp_conj]
        have e : conj (∑ j, ∑ i, Complex.I * (momentum L (K j) i : ℂ) * (sh σ s j i : ℂ)) =
            -∑ j, ∑ i, Complex.I * (momentum L (K j) i : ℂ) * (sh σ s j i : ℂ) := by
          simp only [map_sum, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
            Finset.sum_neg_distrib]
        rw [e]; ring
    _ = _ := integral_mul_const _ _

/-- The sum of the weights which control the average. -/
@[expose] noncomputable def wt (L : ℝ) (K : Fin n → Mode d) : ℝ :=
  ∏ j, ∏ i, (1 + (momentum L (K j) i) ^ 2)⁻¹

theorem summable_wt : Summable (wt L : (Fin n → Mode d) → ℝ) := by
  have hL : 0 < L := Fact.out
  have h0 : Summable fun k : ℤ => 1 / (k : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  have h1 : Summable fun k : ℤ => (1 + (2 * Real.pi / L * (k : ℝ)) ^ 2)⁻¹ := by
    have hq : 0 < (2 * Real.pi / L) ^ 2 := by positivity
    have hz : Summable fun k : ℤ => if k = 0 then (1 : ℝ) else 0 := (hasSum_ite_eq 0 1).summable
    refine ((h0.mul_left ((2 * Real.pi / L) ^ 2)⁻¹).add hz).of_nonneg_of_le
      (fun _ => by positivity) fun k => ?_
    by_cases hk : k = 0
    · simp [hk]
    · have hk' : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      rw [ite_eq_right hk, add_zero, one_div, ← mul_inv, mul_pow]
      exact inv_anti₀ (by positivity) (by linarith)
  obtain ⟨f, hf0, hf, hfs⟩ : ∃ f : ℤ → ℝ, (∀ k, 0 ≤ f k) ∧
      (∀ (k : Mode d) i, (1 + (momentum L k i) ^ 2)⁻¹ = f (k i)) ∧ Summable f :=
    ⟨_, fun _ => by positivity, fun _ _ => rfl, h1⟩
  have h3 := D.summable_fin_prod (m := d) hf0 hfs
  have h4 := D.summable_fin_prod (m := n) (fun _ => Finset.prod_nonneg fun _ _ => hf0 _) h3
  refine h4.congr fun K => ?_
  simp only [wt, hf]

theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun _ _ => ha _
    nlinarith [ha i, mul_nonneg (ha i) h1, mul_le_mul_of_nonneg_left ih (ha i)]

omit [Fact (0 < L)] in
theorem one_add_kin_le (K : Fin n → Mode d) :
    1 + kin L K ≤ ∏ j, ∏ i, (1 + (momentum L (K j) i) ^ 2) := by
  calc 1 + kin L K ≤ 1 + ∑ j, ‖momentum L (K j)‖ ^ 2 := by
        unfold kin
        gcongr with j
        linarith [sq_nonneg ‖momentum L (K j)‖]
    _ ≤ ∏ j, (1 + ‖momentum L (K j)‖ ^ 2) := one_add_sum_le_prod _ _ fun _ => sq_nonneg _
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
        rw [EuclideanSpace.real_norm_sq_eq]
        exact one_add_sum_le_prod _ _ fun _ => sq_nonneg _

/-- The uniform bound for the average. -/
theorem exists_avg_bound (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ e : ℝ), 0 < σ → σ ≤ 1 → 0 ≤ e → ∀ (g : Config d L n → ℂ), Continuous g →
      ∀ G : L2 d L n, (G : Config d L n → ℂ) =ᵐ[volume] g →
      (∀ K, ‖coeff G K‖ ≤ e * (1 + kin L K)) →
      ∀ X, ‖avg σ g X‖ ≤ C * e * σ⁻¹ ^ (4 * (n * d)) := by
  refine ⟨pwc d L n * 25 ^ (n * d) * ∑' K : Fin n → Mode d, wt L K, ?_,
    fun σ e hσ hσ1 he g hg G hG hc X => ?_⟩
  · have := pwc_pos (d := d) (L := L) (n := n)
    have h2 : 0 ≤ ∑' K : Fin n → Mode d, wt L K := tsum_nonneg fun K =>
      Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
    positivity
  have hac := continuous_avg σ hg
  have hmem : MemLp (avg σ g) 2 (volume : Measure (Config d L n)) :=
    hac.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb (K : Fin n → Mode d) : ‖coeff hmem.toLp K‖ ≤ (e * (25 * σ⁻¹ ^ 4) ^ (n * d)) * wt L K := by
    have e1 : coeff hmem.toLp K = (∫ s : Cube n d, Complex.exp (-∑ j, ∑ i, Complex.I *
        (momentum L (K j) i : ℂ) * (sh σ s j i : ℂ))) * coeff G K := by
      have h1 : coeff hmem.toLp K = ∫ X, conj (planeWave L K X) * avg σ g X :=
        integral_congr_ae (hmem.coeFn_toLp.mono fun X hX => by simp only [hX])
      have h2 : coeff G K = ∫ X, conj (planeWave L K X) * g X :=
        integral_congr_ae (hG.mono fun X hX => by simp only [hX])
      rw [h1, h2, integral_conj_planeWave_avg σ hg]
    rw [e1, norm_mul]
    have h3 := norm_integral_cube_le hσ hσ1 fun j i => momentum L (K j) i
    have h4 : ∏ j : Fin n, ∏ i : Fin d, (25 * σ⁻¹ ^ 4 / (1 + (momentum L (K j) i) ^ 2) ^ 2) =
        (25 * σ⁻¹ ^ 4) ^ (n * d) * (wt L K * wt L K) := by
      unfold wt
      rw [← Finset.prod_mul_distrib]
      simp only [← Finset.prod_mul_distrib]
      have h5 (j : Fin n) (i : Fin d) : 25 * σ⁻¹ ^ 4 / (1 + (momentum L (K j) i) ^ 2) ^ 2 =
          (25 * σ⁻¹ ^ 4) * ((1 + (momentum L (K j) i) ^ 2)⁻¹ * (1 + (momentum L (K j) i) ^ 2)⁻¹) := by
        rw [div_eq_mul_inv, sq, mul_inv]
      have h7 : ∏ _j : Fin n, ∏ _i : Fin d, (25 * σ⁻¹ ^ 4) = (25 * σ⁻¹ ^ 4) ^ (n * d) := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm d n]
      rw [← h7]
      simp only [h5, ← Finset.prod_mul_distrib]
    rw [h4] at h3
    have hw : 0 ≤ wt L K := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
    have h6 : wt L K * (1 + kin L K) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (one_add_kin_le K) hw).trans (le_of_eq ?_)
      unfold wt
      simp only [Finset.prod_inv_distrib]
      refine inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2
        fun i _ => by positivity)
    calc _ ≤ (25 * σ⁻¹ ^ 4) ^ (n * d) * (wt L K * wt L K) * (e * (1 + kin L K)) :=
          mul_le_mul h3 (hc K) (norm_nonneg _) (by positivity)
      _ = (e * (25 * σ⁻¹ ^ 4) ^ (n * d)) * wt L K * (wt L K * (1 + kin L K)) := by ring
      _ ≤ (e * (25 * σ⁻¹ ^ 4) ^ (n * d)) * wt L K * 1 := by gcongr
      _ = _ := mul_one _
  refine (norm_le_of_summable_coeff hac hmem.coeFn_toLp hb (summable_wt.mul_left _) X).trans
    (le_of_eq ?_)
  rw [tsum_mul_left, mul_pow, ← pow_mul]
  ring

end NYMomentum.H

end
