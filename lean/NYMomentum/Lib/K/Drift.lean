module

public import NYMomentum.Lib.K.Shift
public import NYMomentum.Lib.K.TeleFour

/-!
# The drift averages to zero

(2351-2366): the derivative of the averaged correlations in the translation, multiplied by a
bounded function on the macroscopic scale, has a vanishing average. The derivative is replaced by a
difference quotient at a fixed distance and the translation is moved to the macroscopic function.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ}

/-- Bounds of the norms of a test function and its derivatives. -/
def DB (f : CcSmooth d) (A : ℝ) : Prop := ‖ccLp f.toCc‖ ≤ A ∧ ∀ i, ‖ccLp (dCc f i)‖ ≤ A

section
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The derivative in the translation (with the opposite sign). -/
def dI (f₁ f₂ g₁ g₂ : CcSmooth d) (i : Fin d) (y : Torus d L) (ψ : sector d L (n + 2)) : ℂ :=
  hD f₁ f₂ g₁ g₂ i y ψ + conj (hD g₁ g₂ f₁ f₂ i y ψ)

theorem dI_eq (f₁ f₂ g₁ g₂ : CcSmooth d) (i : Fin d) (y : Torus d L) (ψ : sector d L (n + 2)) :
    dI f₁ f₂ g₁ g₂ i y ψ = gg f₁.toCc f₂.toCc (dCc g₁ i) g₂.toCc y ψ +
      gg f₁.toCc f₂.toCc g₁.toCc (dCc g₂ i) y ψ + gg (dCc f₁ i) f₂.toCc g₁.toCc g₂.toCc y ψ +
      gg f₁.toCc (dCc f₂ i) g₁.toCc g₂.toCc y ψ := by
  rw [dI, hD, hD, map_add, inner_conj_symm, inner_conj_symm, gg, gg, gg, gg]
  ring

theorem continuous_dI (f₁ f₂ g₁ g₂ : CcSmooth d) (i : Fin d) (ψ : sector d L (n + 2)) :
    Continuous fun y : Torus d L => dI f₁ f₂ g₁ g₂ i y ψ := by
  simp only [dI_eq]
  exact (((continuous_gg _ _ _ _ ψ).add (continuous_gg _ _ _ _ ψ)).add
    (continuous_gg _ _ _ _ ψ)).add (continuous_gg _ _ _ _ ψ)

theorem norm_gg_le {f₁ f₂ g₁ g₂ : CcSmooth d} {A : ℝ} (h1 : DB f₁ A) (h2 : DB f₂ A) (h3 : DB g₁ A)
    (h4 : DB g₂ A) (y : Torus d L) (ψ : sector d L (n + 2)) :
    ‖gg f₁.toCc f₂.toCc g₁.toCc g₂.toCc y ψ‖ ≤ A ^ 4 * ‖ψ‖ ^ 2 := by
  have h := (form4_P4 ψ).bound' (sq_nonneg _) ((norm_tf_le g₁.toCc y).trans h3.1)
    ((norm_tf_le g₂.toCc y).trans h4.1) ((norm_tf_le f₁.toCc y).trans h1.1)
    ((norm_tf_le f₂.toCc y).trans h2.1)
  refine h.trans (le_of_eq (by ring))

instance : (nvol d L).IsAddHaarMeasure := by
  have hL : 0 < L := Fact.out
  exact Measure.IsAddHaarMeasure.smul _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top

/-- Moving the translation to the macroscopic function. -/
theorem norm_shift_le {a : Torus d 1 → ℝ} (ha : Measurable a) {B : ℝ} (hB : ∀ x, |a x| ≤ B)
    {φ : Torus d L → ℂ} (hφ : Continuous φ) {K₀ : ℝ} (hK : ∀ y, ‖φ y‖ ≤ K₀) (w : Torus d L) {κ : ℝ}
    (hκ : 0 < κ) :
    ‖∫ y, (a (C.scaleMap d L y) : ℂ) * (φ (y + w) - φ y) ∂nvol d L‖ ≤
      K₀ * (κ + κ⁻¹ * osc a (C.scaleMap d L (-w))) := by
  have hK0 : 0 ≤ K₀ := (norm_nonneg _).trans (hK 0)
  have hs : Measurable (C.scaleMap d L) := C.continuous_scaleMap.measurable
  have mb : ∀ {b : Torus d L → ℝ} (_ : Measurable b) (_ : ∀ y, |b y| ≤ B) {χ : Torus d L → ℂ}
      (_ : Continuous χ) (_ : ∀ y, ‖χ y‖ ≤ K₀), Integrable (fun y => (b y : ℂ) * χ y) (nvol d L) := by
    intro b hb hb' χ hχ hχ'
    refine Integrable.of_bound ((Complex.measurable_ofReal.comp hb).mul
      hχ.measurable).aestronglyMeasurable (B * K₀) (ae_of_all _ fun y => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hb' y) (hχ' y) (norm_nonneg _) ((abs_nonneg _).trans (hb' y))
  have ma : Measurable fun y : Torus d L => a (C.scaleMap d L y) := ha.comp hs
  have ma' : Measurable fun y : Torus d L => a (C.scaleMap d L (y + -w)) :=
    ha.comp (hs.comp (measurable_add_const (-w)))
  have i1 : Integrable (fun y => (a (C.scaleMap d L y) : ℂ) * φ (y + w)) (nvol d L) :=
    mb ma (fun y => hB _) (hφ.comp (continuous_add_const w)) fun y => hK _
  have i2 := mb ma (fun y => hB _) hφ hK
  have i3 := mb ma' (fun y => hB _) hφ hK
  have e : ∫ y, (a (C.scaleMap d L y) : ℂ) * (φ (y + w) - φ y) ∂nvol d L =
      ∫ y, ((a (C.scaleMap d L (y + -w)) - a (C.scaleMap d L y) : ℝ) : ℂ) * φ y ∂nvol d L := by
    have e1 : ∫ y, (a (C.scaleMap d L y) : ℂ) * φ (y + w) ∂nvol d L =
        ∫ y, (a (C.scaleMap d L (y + -w)) : ℂ) * φ y ∂nvol d L := by
      rw [← integral_add_right_eq_self
        (fun y => (a (C.scaleMap d L (y + -w)) : ℂ) * φ y) w]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only
      rw [add_neg_cancel_right]
    simp only [mul_sub, Complex.ofReal_sub, sub_mul]
    rw [integral_sub i1 i2, integral_sub i3 i2, e1]
  have hsq : Integrable (fun y : Torus d L =>
      ‖a (C.scaleMap d L (y + -w)) - a (C.scaleMap d L y)‖ ^ 2) (nvol d L) := by
    refine Integrable.of_bound ((ma'.sub ma).norm.pow_const 2).aestronglyMeasurable ((2 * B) ^ 2)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [hB (C.scaleMap d L (y + -w)), hB (C.scaleMap d L y)]
  rw [e]
  refine (norm_integral_le_of_norm_le (g := fun y => K₀ * (κ + κ⁻¹ *
    ‖a (C.scaleMap d L (y + -w)) - a (C.scaleMap d L y)‖ ^ 2))
    (((integrable_const κ).add (hsq.const_mul _)).const_mul _) (ae_of_all _ fun y => ?_)).trans
    (le_of_eq ?_)
  · rw [norm_mul, Complex.norm_real, mul_comm]
    set t := ‖a (C.scaleMap d L (y + -w)) - a (C.scaleMap d L y)‖
    have h1 : t ≤ κ + κ⁻¹ * t ^ 2 := by
      have h2 : 0 ≤ κ⁻¹ * (t - κ) ^ 2 := by positivity
      have h3 : κ⁻¹ * (t - κ) ^ 2 = κ⁻¹ * t ^ 2 + κ - 2 * t := by
        field_simp
        ring
      have h4 : 0 ≤ t := norm_nonneg _
      linarith
    exact mul_le_mul (hK y) h1 (norm_nonneg _) hK0
  · rw [integral_const_mul, integral_add (integrable_const κ) (hsq.const_mul _), integral_const_mul,
      osc_scale ha.stronglyMeasurable (-w)]
    simp

end

/-- The first order expansion of the correlations in the translation. -/
theorem exists_gg_step {f₁ f₂ g₁ g₂ : CcSmooth d} {A : ℝ} (h1 : DB f₁ A) (h2 : DB f₂ A)
    (h3 : DB g₁ A) (h4 : DB g₂ A) {ρ : ℝ}
    (hf1 : ∀ x, ρ < ‖x‖ → f₁.toCc.1 x = 0 ∧ ∀ i, (dCc f₁ i).1 x = 0)
    (hf2 : ∀ x, ρ < ‖x‖ → f₂.toCc.1 x = 0 ∧ ∀ i, (dCc f₂ i).1 x = 0)
    (hg1 : ∀ x, ρ < ‖x‖ → g₁.toCc.1 x = 0 ∧ ∀ i, (dCc g₁ i).1 x = 0)
    (hg2 : ∀ x, ρ < ‖x‖ → g₂.toCc.1 x = 0 ∧ ∀ i, (dCc g₂ i).1 x = 0) (i : Fin d) {η : ℝ}
    (hη : 0 < η) :
    ∃ h : ℝ, 0 < h ∧ ∀ (L : ℝ) [Fact (0 < L)], 2 * (ρ + 2) < L → ∀ (n : ℕ) (y : Torus d L)
      (ψ : sector d L (n + 2)),
      ‖gg f₁.toCc f₂.toCc g₁.toCc g₂.toCc (y + cl L (h • ei i)) ψ -
          gg f₁.toCc f₂.toCc g₁.toCc g₂.toCc y ψ + h * dI f₁ f₂ g₁ g₂ i y ψ‖ ≤
        η * h * ‖ψ‖ ^ 2 := by
  have hA : 0 ≤ A := (norm_nonneg _).trans h1.1
  set η' := min 1 (η / (8 * (A ^ 3 + 1))) with hη'
  have hp : 0 < η' := lt_min one_pos (by positivity)
  obtain ⟨a₁, ha₁, s1⟩ := exists_tf_step f₁ i hf1 hp
  obtain ⟨a₂, ha₂, s2⟩ := exists_tf_step f₂ i hf2 hp
  obtain ⟨a₃, ha₃, s3⟩ := exists_tf_step g₁ i hg1 hp
  obtain ⟨a₄, ha₄, s4⟩ := exists_tf_step g₂ i hg2 hp
  set h := min (min (min a₁ a₂) (min a₃ a₄)) (η / (12 * (A ^ 3 + 1) * (A + 1))) with hh
  have hh0 : 0 < h := lt_min (lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄)) (by positivity)
  have b1 : h ≤ a₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have b2 : h ≤ a₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have b3 : h ≤ a₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have b4 : h ≤ a₄ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨h, hh0, fun L _ hL n y ψ => ?_⟩
  set y' := y + cl L (h • ei i)
  have key := (form4_P4 ψ).expand (sq_nonneg _) (t := h) (η := η') hh0.le
    ((norm_tf_le g₁.toCc y).trans h3.1) ((norm_tf_le g₂.toCc y).trans h4.1)
    ((norm_tf_le f₁.toCc y).trans h1.1) ((norm_tf_le g₂.toCc y').trans h4.1)
    ((norm_tf_le f₁.toCc y').trans h1.1) ((norm_tf_le f₂.toCc y').trans h2.1)
    ((norm_tf_le (dCc g₁ i) y).trans (h3.2 i)) ((norm_tf_le (dCc g₂ i) y).trans (h4.2 i))
    ((norm_tf_le (dCc f₁ i) y).trans (h1.2 i)) ((norm_tf_le (dCc f₂ i) y).trans (h2.2 i))
    (s3 h hh0.le b3 L hL y) (s4 h hh0.le b4 L hL y) (s1 h hh0.le b1 L hL y) (s2 h hh0.le b2 L hL y)
  rw [dI_eq]
  refine key.trans ?_
  have c1 : A ^ 3 * (4 * η') ≤ η / 2 := by
    have : η' ≤ η / (8 * (A ^ 3 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have c2 : A ^ 3 * (6 * (A + η') * h) ≤ η / 2 := by
    have q : h ≤ η / (12 * (A ^ 3 + 1) * (A + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at q
    have q1 : η' ≤ 1 := min_le_left _ _
    have q2 : A ^ 3 * (6 * (A + η') * h) ≤ (A ^ 3 + 1) * (6 * (A + 1) * h) := by
      gcongr
      linarith
    linarith
  calc ‖ψ‖ ^ 2 * A ^ 3 * (4 * η' + 6 * (A + η') * h) * h
      = (A ^ 3 * (4 * η') + A ^ 3 * (6 * (A + η') * h)) * (h * ‖ψ‖ ^ 2) := by ring
    _ ≤ (η / 2 + η / 2) * (h * ‖ψ‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- **The drift averages to zero** (2351-2366). -/
theorem eventually_drift_le {f₁ f₂ g₁ g₂ : CcSmooth d} {A : ℝ} (h1 : DB f₁ A) (h2 : DB f₂ A)
    (h3 : DB g₁ A) (h4 : DB g₂ A) {ρ : ℝ}
    (hf1 : ∀ x, ρ < ‖x‖ → f₁.toCc.1 x = 0 ∧ ∀ i, (dCc f₁ i).1 x = 0)
    (hf2 : ∀ x, ρ < ‖x‖ → f₂.toCc.1 x = 0 ∧ ∀ i, (dCc f₂ i).1 x = 0)
    (hg1 : ∀ x, ρ < ‖x‖ → g₁.toCc.1 x = 0 ∧ ∀ i, (dCc g₁ i).1 x = 0)
    (hg2 : ∀ x, ρ < ‖x‖ → g₂.toCc.1 x = 0 ∧ ∀ i, (dCc g₂ i).1 x = 0) (i : Fin d)
    {a : Torus d 1 → ℝ} (ha : Measurable a) {B : ℝ} (hB : ∀ x, |a x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (_ : Fact (0 < L)) (n : ℕ) (ψ : sector d L (n + 2)),
      ‖∫ y, (a (C.scaleMap d L y) : ℂ) * dI f₁ f₂ g₁ g₂ i y ψ ∂nvol d L‖ ≤ ε * ‖ψ‖ ^ 2 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨h, hh, H⟩ := exists_gg_step h1 h2 h3 h4 hf1 hf2 hg1 hg2 i
    (η := ε / (2 * (B + 1))) (by positivity)
  set κ := h * ε / (4 * (A ^ 4 + 1)) with hκ
  have hA4 : 0 ≤ A ^ 4 := by positivity
  have hκ0 : 0 < κ := by positivity
  have tosc := tendsto_osc (b := a) ha.aestronglyMeasurable hB
  obtain ⟨r, hr, hosc⟩ := Metric.eventually_nhds_iff.1
    (tosc.eventually_lt_const (show 0 < κ ^ 2 by positivity))
  filter_upwards [eventually_gt_atTop (2 * (ρ + 2)), eventually_gt_atTop (h / r)]
    with L hL1 hL2 hF n ψ
  have hL0 : 0 < L := hF.out
  set v : Space d := h • ei i with hv
  set φ : Torus d L → ℂ := fun y => gg f₁.toCc f₂.toCc g₁.toCc g₂.toCc y ψ with hφ
  have hφc : Continuous φ := continuous_gg _ _ _ _ ψ
  have hφb : ∀ y, ‖φ y‖ ≤ A ^ 4 * ‖ψ‖ ^ 2 := fun y => norm_gg_le h1 h2 h3 h4 y ψ
  have hs : Measurable (C.scaleMap d L) := C.continuous_scaleMap.measurable
  have o1 : osc a (C.scaleMap d L (-cl L v)) ≤ κ ^ 2 := by
    refine (hosc ?_).le
    rw [dist_zero_right]
    have o2 : ‖rep (-cl L v)‖ ≤ h := by
      rw [norm_rep_neg]
      exact (norm_rep_cl_le v).trans (norm_smul_ei hh.le i).le
    refine (J.norm_scaleMap_le hh.le o2).trans_lt ?_
    rw [div_lt_iff₀ hL0]
    rwa [div_lt_iff₀' hr] at hL2
  have S := norm_shift_le ha hB hφc hφb (cl L v) hκ0
  have int : ∀ {χ : Torus d L → ℂ}, Continuous χ →
      Integrable (fun y => (a (C.scaleMap d L y) : ℂ) * χ y) (nvol d L) := by
    intro χ hχ
    refine (hχ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).bdd_mul
      (c := B) (Complex.measurable_ofReal.comp (ha.comp hs)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Complex.norm_real]
    exact hB _
  have cd : Continuous fun y : Torus d L => φ (y + cl L v) - φ y :=
    (hφc.comp (continuous_add_const _)).sub hφc
  have cI := continuous_dI (L := L) f₁ f₂ g₁ g₂ i ψ
  have T : ‖∫ y, (a (C.scaleMap d L y) : ℂ) *
      (φ (y + cl L v) - φ y + h * dI f₁ f₂ g₁ g₂ i y ψ) ∂nvol d L‖ ≤
      B * (ε / (2 * (B + 1)) * h * ‖ψ‖ ^ 2) := by
    refine (norm_integral_le_of_norm_le_const (C := B * (ε / (2 * (B + 1)) * h * ‖ψ‖ ^ 2))
      (ae_of_all _ fun y => ?_)).trans (by simp)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hB _) (H L hL1 n y ψ) (norm_nonneg _) hB0
  have e : (h : ℂ) * ∫ y, (a (C.scaleMap d L y) : ℂ) * dI f₁ f₂ g₁ g₂ i y ψ ∂nvol d L =
      (∫ y, (a (C.scaleMap d L y) : ℂ) *
        (φ (y + cl L v) - φ y + h * dI f₁ f₂ g₁ g₂ i y ψ) ∂nvol d L) -
      ∫ y, (a (C.scaleMap d L y) : ℂ) * (φ (y + cl L v) - φ y) ∂nvol d L := by
    have cs : Continuous fun y : Torus d L =>
        φ (y + cl L v) - φ y + h * dI f₁ f₂ g₁ g₂ i y ψ := cd.add (continuous_const.mul cI)
    rw [← integral_sub (int cs) (int cd), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    ring
  have N := congrArg norm e
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le] at N
  have N2 := N.le.trans ((norm_sub_le _ _).trans (add_le_add T S))
  have u1 : B * (ε / (2 * (B + 1)) * h * ‖ψ‖ ^ 2) ≤ ε / 2 * h * ‖ψ‖ ^ 2 := by
    have : B * (ε / (2 * (B + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc _ = B * (ε / (2 * (B + 1))) * (h * ‖ψ‖ ^ 2) := by ring
      _ ≤ ε / 2 * (h * ‖ψ‖ ^ 2) := by gcongr
      _ = _ := by ring
  have u2 : A ^ 4 * ‖ψ‖ ^ 2 * (κ + κ⁻¹ * osc a (C.scaleMap d L (-cl L v))) ≤
      ε / 2 * h * ‖ψ‖ ^ 2 := by
    have w1 : κ⁻¹ * osc a (C.scaleMap d L (-cl L v)) ≤ κ := by
      rw [inv_mul_le_iff₀ hκ0, ← sq]; exact o1
    have w2 : A ^ 4 * (2 * κ) ≤ ε / 2 * h := by
      have w3 : κ * (4 * (A ^ 4 + 1)) = h * ε := by rw [hκ]; field_simp
      nlinarith
    calc A ^ 4 * ‖ψ‖ ^ 2 * (κ + κ⁻¹ * osc a (C.scaleMap d L (-cl L v)))
        ≤ A ^ 4 * ‖ψ‖ ^ 2 * (κ + κ) := by gcongr
      _ = A ^ 4 * (2 * κ) * ‖ψ‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have fin : h * ‖∫ y, (a (C.scaleMap d L y) : ℂ) * dI f₁ f₂ g₁ g₂ i y ψ ∂nvol d L‖ ≤
      h * (ε * ‖ψ‖ ^ 2) := by linarith
  exact le_of_mul_le_mul_left fin hh

end NYMomentum.K

end
