module

public import NYMomentum.Defs.DensityMatrixDensity
public import NYMomentum.Defs.DensityMatrixKineticDensity
public import NYMomentum.Defs.TightDense
public import NYMomentum.Lib.E.MeasLimit
public import NYMomentum.Lib.E.TimeWeights

/-!
# Time averages, their mass, and tightness (tex 1362-1364, 1385-1386, 2070-2076)

The averaged measure is the momentum measure of the averaged state. Tightness follows from a bound on
the kinetic energy density by Chebyshev's inequality.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.L

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- The averaged measure is the momentum measure of the averaged state. -/
theorem averagedMeasure_eq_mix (Γ : DensityMatrix d L) (W : Interaction d R) (t₀ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) [IsProbabilityMeasure (E.unif t₀ τ)] :
    Γ.averagedMeasure W t₀ τ = (E.mix (E.unif t₀ τ) Γ W).momentumMeasure := by
  have hL : 0 < L := Fact.out
  ext s hs
  rw [DensityMatrix.averagedMeasure, DensityMatrix.momentumMeasure, smul_apply,
    smul_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs, smul_eq_mul, smul_eq_mul,
    mul_inv, ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal τ⁻¹), mul_assoc,
    ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun k => ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, E.ofReal_N_mix, E.unif,
    lintegral_smul_measure, smul_eq_mul, mul_assoc]

/-- Conservation of the particle number. -/
theorem density_evolve (W : Interaction d R) (Γ : DensityMatrix d L) (t : ℝ) :
    (Γ.evolve W t).density = Γ.density := by
  have h0 : (Γ.evolve W 0).op = Γ.op := by
    rw [E.evolve_op, neg_zero, A.propagator_zero, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]
  have h1 : (Γ.evolve W 0).momentumMeasure = Γ.momentumMeasure := by
    rw [DensityMatrix.momentumMeasure, DensityMatrix.momentumMeasure]
    simp only [DensityMatrix.N, h0]
  rw [DensityMatrix.density, DensityMatrix.density, E.mass_evolve Γ W t 0, h1]

/-- Mass of the averaged measure (tex 1363). -/
theorem averagedMeasure_univ (Γ : DensityMatrix d L) (W : Interaction d R) (t₀ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : Γ.averagedMeasure W t₀ τ Set.univ = Γ.density := by
  have := E.isProbabilityMeasure_unif t₀ hτ
  have h := E.lintegral_momentumMeasure_mix (E.unif t₀ τ) Γ W (F := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul] at h
  rw [averagedMeasure_eq_mix Γ W t₀ hτ, h]
  refine (lintegral_congr fun t => density_evolve W Γ t).trans ?_
  rw [lintegral_const, measure_univ (μ := E.unif t₀ τ), mul_one]

/-- For a stationary state the time average can be omitted (tex 1364). -/
theorem averagedMeasure_of_stationary (Γ : DensityMatrix d L) (W : Interaction d R)
    (hs : ∀ t, Γ.evolve W t = Γ) (t₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Γ.averagedMeasure W t₀ τ = Γ.momentumMeasure := by
  have := E.isProbabilityMeasure_unif t₀ hτ
  have hN : ∀ k, (E.mix (E.unif t₀ τ) Γ W).N k = Γ.N k := fun k => by
    rw [E.N_mix]
    simp_rw [hs]
    rw [integral_const, probReal_univ, one_smul]
  rw [averagedMeasure_eq_mix Γ W t₀ hτ, DensityMatrix.momentumMeasure, DensityMatrix.momentumMeasure]
  simp_rw [hN]

/-- A kinetic bound at all times passes to the time average. -/
theorem averagedMeasure_kinetic_le (Γ : DensityMatrix d L) (W : Interaction d R) (t₀ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) {C : ℝ≥0∞} (h : ∀ t, (Γ.evolve W t).kineticDensity ≤ C) :
    ∫⁻ p, ENNReal.ofReal (‖p‖ ^ 2 / 2) ∂Γ.averagedMeasure W t₀ τ ≤ C := by
  have := E.isProbabilityMeasure_unif t₀ hτ
  rw [averagedMeasure_eq_mix Γ W t₀ hτ, E.lintegral_momentumMeasure_mix _ _ _ (by fun_prop)]
  refine (lintegral_mono fun t => h t).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- A bound on the kinetic energy gives tightness (tex 1385). -/
theorem isTight_of_kinetic {ι : Type*} (μ : ι → Measure (Space d)) (C : ℝ)
    (h : ∀ j, ∫⁻ p, ENNReal.ofReal (‖p‖ ^ 2 / 2) ∂μ j ≤ ENNReal.ofReal C) :
    IsTightMeasureSet (Set.range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε'
  · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  have hε0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
  set r : ℝ := 2 * (|C| / ε.toReal) + 1 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith [show 0 ≤ |C| / ε.toReal by positivity]
  refine ⟨Metric.closedBall 0 r, isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨j, rfl⟩
  have h1 : (Metric.closedBall (0 : Space d) r)ᶜ ⊆
      {p | ENNReal.ofReal (r / 2) ≤ ENNReal.ofReal (‖p‖ ^ 2 / 2)} := by
    intro p hp
    rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hp
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  have hr0 : ENNReal.ofReal (r / 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
  refine (measure_mono h1).trans ?_
  refine (meas_ge_le_lintegral_div (by fun_prop) hr0 ENNReal.ofReal_ne_top).trans ?_
  refine (ENNReal.div_le_div_right (h j) _).trans ?_
  rw [ENNReal.div_le_iff hr0 ENNReal.ofReal_ne_top, ← ENNReal.ofReal_toReal hε',
    ← ENNReal.ofReal_mul hε0.le]
  refine ENNReal.ofReal_le_ofReal ((le_abs_self C).trans ?_)
  have : ε.toReal * (r / 2) = |C| + ε.toReal / 2 := by rw [hr]; field_simp
  linarith

/-- Tightness and two-sided bounds on the mass. -/
theorem tightDense_of_bounds (μ : ℕ → Measure (Space d)) {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ j in atTop, ENNReal.ofReal c ≤ μ j Set.univ ∧ μ j Set.univ ≤ ENNReal.ofReal C ∧
      ∫⁻ p, ENNReal.ofReal (‖p‖ ^ 2 / 2) ∂μ j ≤ ENNReal.ofReal C) : TightDense μ := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  refine ⟨⟨J, ?_⟩, ?_, ?_⟩
  · have h1 := isTight_of_kinetic (fun j : Set.Ici J => μ j) C fun j => (hJ j j.2).2.2
    rwa [Set.image_eq_range]
  · exact (ENNReal.ofReal_pos.2 hc).trans_le
      (le_liminf_of_le (by isBoundedDefault) (h.mono fun j hj => hj.1))
  · exact (limsup_le_of_le (by isBoundedDefault) (h.mono fun j hj => hj.2.1)).trans_lt
      ENNReal.ofReal_lt_top

/-- The hypotheses of `t:large` for time averages. -/
theorem tightDense_averaged (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]
    (Γ : ∀ j, DensityMatrix d (Ls j)) (W : Interaction d R) (t₀ τ : ℕ → ℝ) {c C : ℝ} (hc : 0 < c)
    (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j)
    (h : ∀ᶠ j in atTop, ENNReal.ofReal c ≤ (Γ j).density ∧ (Γ j).density ≤ ENNReal.ofReal C ∧
      ∀ t, ((Γ j).evolve W t).kineticDensity ≤ ENNReal.ofReal C) :
    TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j) := by
  obtain ⟨τ₀, h0, hτ⟩ := hτ
  refine tightDense_of_bounds (C := C) _ hc ?_
  filter_upwards [hτ, h] with j h1 h2
  have h3 : 0 < τ j := h0.trans_le h1
  rw [averagedMeasure_univ _ _ _ h3]
  exact ⟨h2.1, h2.2.1, averagedMeasure_kinetic_le _ _ _ h3 h2.2.2⟩

end NYMomentum.L

end
