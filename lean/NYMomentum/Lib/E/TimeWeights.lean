module

public import NYMomentum.Defs.DensityMatrixAveragedMeasure
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Lib.E.Mix

/-!
# The three time weights

The uniform distributions on the two halves of `[t₀, t₀ + τ]` and their mean, the triangular
distribution, which is the law of the sum of two independent uniform variables. The momentum
measures of the corresponding time averages are dominated by the averaged measure.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

/-- The uniform distribution on `[a, a + h]`. -/
def unif (a h : ℝ) : Measure ℝ := ENNReal.ofReal h⁻¹ • volume.restrict (Set.Icc a (a + h))

/-- The uniform distribution is a probability measure. -/
theorem isProbabilityMeasure_unif (a : ℝ) {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (unif a h) := by
  refine ⟨?_⟩
  rw [unif, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), add_sub_cancel_left, inv_mul_cancel₀ hh.ne',
    ENNReal.ofReal_one]

/-- The triangular distribution on `[a, a + 2 h]`. -/
def tent (a h : ℝ) : Measure ℝ := ((unif a h).prod (unif 0 h)).map fun p => p.1 + p.2

/-- The triangular distribution is a probability measure. -/
theorem isProbabilityMeasure_tent (a : ℝ) {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (tent a h) := by
  have h1 := isProbabilityMeasure_unif a hh
  have h2 := isProbabilityMeasure_unif 0 hh
  have hm : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

/-- Uniform distributions are dominated by the Lebesgue measure on a larger interval. -/
theorem unif_le {a h : ℝ} {s : Set ℝ} (hs : Set.Icc a (a + h) ⊆ s) :
    unif a h ≤ ENNReal.ofReal h⁻¹ • volume.restrict s :=
  Measure.le_iff.2 fun A _ => by
    rw [unif, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_mono hs le_rfl A) _

/-- The triangular distribution is dominated by the Lebesgue measure on the interval. -/
theorem tent_le (a : ℝ) {h : ℝ} (hh : 0 < h) :
    tent a h ≤ ENNReal.ofReal h⁻¹ • volume.restrict (Set.Icc a (a + 2 * h)) := by
  have i1 := isProbabilityMeasure_unif a hh
  have i2 := isProbabilityMeasure_unif 0 hh
  refine Measure.le_iff.2 fun A hA => ?_
  have hm : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  rw [tent, Measure.map_apply hm hA, Measure.prod_apply_symm (hm hA)]
  have hb : ∀ᵐ u ∂unif 0 h, (unif a h) ((fun s => (s, u)) ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' A)) ≤
      (ENNReal.ofReal h⁻¹ • volume.restrict (Set.Icc a (a + 2 * h))) A := by
    have h1 : ∀ᵐ u ∂unif 0 h, u ∈ Set.Icc 0 (0 + h) :=
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
    filter_upwards [h1] with u hu
    have hm2 : MeasurableSet ((fun s : ℝ => s + u) ⁻¹' A) := (measurable_add_const u) hA
    change (unif a h) ((fun s : ℝ => s + u) ⁻¹' A) ≤ _
    rw [unif, smul_apply, smul_apply, Measure.restrict_apply hm2,
      Measure.restrict_apply hA]
    refine mul_le_mul_right ?_ _
    calc volume ((fun s : ℝ => s + u) ⁻¹' A ∩ Set.Icc a (a + h))
        ≤ volume ((fun s : ℝ => s + u) ⁻¹' (A ∩ Set.Icc a (a + 2 * h))) := by
          refine measure_mono fun s hs => ⟨hs.1, ?_, ?_⟩
          · change a ≤ s + u; linarith [hs.2.1, hu.1]
          · change s + u ≤ _; linarith [hs.2.2, hu.2]
      _ = volume (A ∩ Set.Icc a (a + 2 * h)) := measure_preimage_add_right _ _ _
  refine (lintegral_mono_ae hb).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- Integrals against the uniform distribution. -/
theorem integral_unif (a : ℝ) {h : ℝ} (hh : 0 < h) (f : ℝ → ℂ) :
    ∫ t, f t ∂unif a h = (h : ℂ)⁻¹ * ∫ t in a..(a + h), f t := by
  rw [unif, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    Complex.real_smul, Complex.ofReal_inv]

/-- Continuous functions are integrable for the uniform distribution. -/
theorem integrable_unif (a h : ℝ) {f : ℝ → ℂ} (hf : Continuous f) : Integrable f (unif a h) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).smul_measure ENNReal.ofReal_ne_top

/-- **The triangular average of a derivative** is a difference of two uniform averages. -/
theorem integral_tent (a : ℝ) {h : ℝ} (hh : 0 < h) {g c : ℝ → ℂ} (hc : Continuous c)
    (hg : Continuous g) (hd : ∀ t, HasDerivAt g (-Complex.I * c t) t) {M : ℝ}
    (hM : ∀ t, ‖c t‖ ≤ M) :
    ∫ t, c t ∂tent a h =
      Complex.I * (h : ℂ)⁻¹ * (∫ t, g t ∂unif (a + h) h - ∫ t, g t ∂unif a h) := by
  have i1 := isProbabilityMeasure_unif a hh
  have i2 := isProbabilityMeasure_unif 0 hh
  have hm : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  have hi : Integrable (fun p : ℝ × ℝ => c (p.1 + p.2)) ((unif a h).prod (unif 0 h)) :=
    Integrable.of_bound (hc.comp continuous_add).aestronglyMeasurable M
      (ae_of_all _ fun p => hM _)
  rw [tent, integral_map hm.aemeasurable hc.aestronglyMeasurable, integral_prod _ hi]
  have h1 : ∀ s, ∫ u, c (s + u) ∂unif 0 h = Complex.I * (h : ℂ)⁻¹ * (g (s + h) - g s) := by
    intro s
    have h2 : ∫ u in s..(s + h), -Complex.I * c u = g (s + h) - g s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((continuous_const.mul hc).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at h2
    rw [integral_unif 0 hh, zero_add, intervalIntegral.integral_comp_add_left (fun u => c u) s,
      add_zero, ← h2]
    linear_combination ((h : ℂ)⁻¹ * ∫ u in s..(s + h), c u) * Complex.I_mul_I
  simp_rw [h1]
  have i3 : Integrable (fun s => g (s + h)) (unif a h) :=
    integrable_unif _ _ (hg.comp (continuous_add_const h))
  rw [integral_const_mul, integral_sub i3 (integrable_unif _ _ hg)]
  congr 2
  rw [integral_unif a hh, integral_unif (a + h) hh,
    intervalIntegral.integral_comp_add_right (fun u => g u) h]

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- Integrals against the momentum measure of a time average. -/
theorem lintegral_momentumMeasure_mix (κ : Measure ℝ) [IsProbabilityMeasure κ]
    (Γ : DensityMatrix d L) (W : Interaction d R) {F : Space d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(mix κ Γ W).momentumMeasure =
      ∫⁻ t, ∫⁻ p, F p ∂(Γ.evolve W t).momentumMeasure ∂κ := by
  have h : ∀ Γ' : DensityMatrix d L, ∫⁻ p, F p ∂Γ'.momentumMeasure =
      ENNReal.ofReal ((L ^ d)⁻¹) * ∑' k, ENNReal.ofReal (Γ'.N k) * F (momentum L k) := by
    intro Γ'
    rw [DensityMatrix.momentumMeasure, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
    congr 1
    refine tsum_congr fun k => ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ hF, smul_eq_mul]
  have hm : ∀ k, Measurable fun t => ENNReal.ofReal ((Γ.evolve W t).N k) := fun k =>
    (continuous_N_evolve Γ W k).measurable.ennreal_ofReal
  simp_rw [h]
  rw [lintegral_const_mul _ (Measurable.tsum fun k => (hm k).mul_const _),
    lintegral_tsum fun k => ((hm k).mul_const _).aemeasurable]
  congr 1
  refine tsum_congr fun k => ?_
  rw [lintegral_mul_const _ (hm k), ofReal_N_mix]

/-- **Domination** of the momentum measure of a time average by the averaged measure. -/
theorem momentumMeasure_mix_le (κ : Measure ℝ) [IsProbabilityMeasure κ]
    (Γ : DensityMatrix d L) (W : Interaction d R) (t₀ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hκ : κ ≤ ENNReal.ofReal (τ / 2)⁻¹ • volume.restrict (Set.Icc t₀ (t₀ + τ))) :
    (mix κ Γ W).momentumMeasure ≤ (2 : ℝ≥0∞) • Γ.averagedMeasure W t₀ τ := by
  have hL : 0 < L := Fact.out
  refine Measure.le_iff.2 fun A hA => ?_
  rw [DensityMatrix.momentumMeasure, DensityMatrix.averagedMeasure, smul_apply,
    smul_apply, smul_apply, Measure.sum_apply _ hA, Measure.sum_apply _ hA,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [ofReal_N_mix]
  calc ENNReal.ofReal ((L ^ d)⁻¹) * ∫⁻ t, ENNReal.ofReal ((Γ.evolve W t).N k) ∂κ
      ≤ ENNReal.ofReal ((L ^ d)⁻¹) * (ENNReal.ofReal (τ / 2)⁻¹ *
        ∫⁻ t in Set.Icc t₀ (t₀ + τ), ENNReal.ofReal ((Γ.evolve W t).N k)) := by
        gcongr
        refine (lintegral_mono' hκ le_rfl).trans_eq ?_
        rw [lintegral_smul_measure, smul_eq_mul]
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        field_simp

end NYMomentum.E

end
