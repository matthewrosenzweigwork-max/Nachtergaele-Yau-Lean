module

public import NYMomentum.Defs.TightDense
public import NYMomentum.Defs.LimitsBlowUp
public import NYMomentum.Defs.CutBlowUp
public import NYMomentum.Lib.M.Slater
public import NYMomentum.Lib.M.ShortTime
public import NYMomentum.Lib.M.LatticeLimit
public import NYMomentum.Lib.H.Cutoff
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Shrinking averaging intervals

For measures that are close to the lattice measure of the modes in a ball, the weak limit is the
uniform measure on the ball. The sequence is tight, but neither its limits nor its cutoff
exponential moments blow up.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

public section

namespace NYMomentum.M

variable {d : ℕ}

/-- `ν j` is `1 / Ls j`-close to the lattice measure of the finite set `S j` of modes. -/
def NearLattice (Ls : ℕ → ℝ) (S : ℕ → Finset (Mode d)) (ν : ℕ → Measure (Space d)) : Prop :=
  ∀ (j : ℕ) (F : Space d → ℝ≥0∞),
    ENNReal.ofReal (1 - (Ls j)⁻¹) * (ENNReal.ofReal ((Ls j ^ d)⁻¹) *
      ∑ q ∈ S j, F (momentum (Ls j) q)) ≤ ∫⁻ p, F p ∂ν j ∧
    ∀ M : ℝ≥0∞, (∀ p, p ∉ (momentum (Ls j) '' (S j : Set (Mode d))) → F p ≤ M) →
      ∫⁻ p, F p ∂ν j ≤ ENNReal.ofReal ((Ls j ^ d)⁻¹) *
        (∑ q ∈ S j, F (momentum (Ls j) q) + ENNReal.ofReal (Ls j)⁻¹ * M)

/-- The uniform measure on the ball, with density `(2π)^{-d}`. -/
noncomputable def ballMeas (d : ℕ) (k : ℝ) : Measure (Space d) :=
  ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume.restrict {p : Space d | ‖p‖ ≤ k}

theorem ball_eq (k : ℝ) : {p : Space d | ‖p‖ ≤ k} = Metric.closedBall 0 k := by
  ext p; simp

theorem isFiniteMeasure_ballMeas (k : ℝ) : IsFiniteMeasure (ballMeas d k) := by
  have : IsFiniteMeasure (volume.restrict {p : Space d | ‖p‖ ≤ k}) := ⟨by
    rw [Measure.restrict_apply_univ, ball_eq]
    exact measure_closedBall_lt_top⟩
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem ballMeas_univ_pos {k : ℝ} (hk : 0 < k) : 0 < ballMeas d k Set.univ := by
  have := Real.pi_pos
  rw [ballMeas, smul_apply, Measure.restrict_apply_univ, ball_eq, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (Metric.measure_closedBall_pos volume _ hk).ne'

theorem not_tailBlowUp_ballMeas (k : ℝ) : ¬ TailBlowUp (ballMeas d k) := by
  intro h
  have h1 := h 1 one_pos
  have h2 : (fun M : ℝ => ENNReal.ofReal (Real.exp (1 * M)) * ballMeas d k {p | M < ‖p‖})
      =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop k] with M hM
    have h3 : volume.restrict {p : Space d | ‖p‖ ≤ k} {p | M < ‖p‖} = 0 := by
      rw [Measure.restrict_apply (measurableSet_lt measurable_const measurable_norm)]
      convert measure_empty (μ := (volume : Measure (Space d)))
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
        not_le]
      intro h4
      linarith
    rw [ballMeas, smul_apply, h3, smul_zero, mul_zero]
  exact ENNReal.zero_ne_top (tendsto_nhds_unique (tendsto_const_nhds.congr' h2.symm) h1)

variable {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)] {S : ℕ → Finset (Mode d)}
  {ν : ℕ → Measure (Space d)} {k : ℝ}

theorem ofReal_inv_pow_le_one {L : ℝ} (hL : 1 ≤ L) : ENNReal.ofReal ((L ^ d)⁻¹) ≤ 1 :=
  ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (one_le_pow₀ hL))

/-- Integrals of bounded continuous functions converge to those of the uniform measure. -/
theorem NearLattice.tendsto_lintegral (h : NearLattice Ls S ν) (hL : Tendsto Ls atTop atTop)
    (hk : 0 < k) (hS : ∀ j q, q ∈ S j ↔ ‖momentum (Ls j) q‖ ≤ k) {f : Space d → ℝ≥0∞}
    (hf : Continuous f) {M : ℝ≥0∞} (hM : M ≠ ∞) (hfM : ∀ p, f p ≤ M) :
    Tendsto (fun j => ∫⁻ p, f p ∂ν j) atTop (𝓝 (∫⁻ p, f p ∂ballMeas d k)) := by
  have h1 := tendsto_lattice_ball hf hM hfM hk hL S hS
  rw [ballMeas, lintegral_smul_measure, smul_eq_mul]
  have hinv : Tendsto (fun j => (Ls j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun j => ENNReal.ofReal (1 - (Ls j)⁻¹) * (ENNReal.ofReal ((Ls j ^ d)⁻¹) *
      ∑ q ∈ S j, f (momentum (Ls j) q)))
    (h := fun j => ENNReal.ofReal ((Ls j ^ d)⁻¹) * ∑ q ∈ S j, f (momentum (Ls j) q) +
      ENNReal.ofReal (Ls j)⁻¹ * M) ?_ ?_ (Eventually.of_forall fun j => (h j f).1) ?_
  · have h2 : Tendsto (fun j => ENNReal.ofReal (1 - (Ls j)⁻¹)) atTop (𝓝 1) := by
      have h3 := ENNReal.tendsto_ofReal (hinv.const_sub 1)
      rwa [sub_zero, ENNReal.ofReal_one] at h3
    have h4 := ENNReal.Tendsto.mul h2 (Or.inl one_ne_zero) h1 (Or.inr ENNReal.one_ne_top)
    rwa [one_mul] at h4
  · have h3 := ENNReal.tendsto_ofReal hinv
    rw [ENNReal.ofReal_zero] at h3
    have h4 := h1.add (ENNReal.Tendsto.mul_const h3 (Or.inr hM))
    rwa [zero_mul, add_zero] at h4
  · filter_upwards [hL.eventually_ge_atTop 1] with j hj
    refine ((h j f).2 M fun p _ => hfM p).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left' (ofReal_inv_pow_le_one hj))

omit [∀ j, Fact (0 < Ls j)] in
theorem NearLattice.isFiniteMeasure (h : NearLattice Ls S ν) (j : ℕ) : IsFiniteMeasure (ν j) := ⟨by
  have h1 := (h j fun _ => 1).2 1 fun _ _ => le_rfl
  rw [lintegral_const, one_mul] at h1
  refine h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  rw [mul_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top _, ENNReal.ofReal_lt_top⟩⟩

theorem NearLattice.tendsto_univ (h : NearLattice Ls S ν) (hL : Tendsto Ls atTop atTop)
    (hk : 0 < k) (hS : ∀ j q, q ∈ S j ↔ ‖momentum (Ls j) q‖ ≤ k) :
    Tendsto (fun j => ν j Set.univ) atTop (𝓝 (ballMeas d k Set.univ)) := by
  have h1 := h.tendsto_lintegral hL hk hS (f := fun _ => 1) continuous_const ENNReal.one_ne_top
    fun _ => le_rfl
  simpa using h1

/-- **The weak limit** is the uniform measure on the ball. -/
theorem NearLattice.tendsto_integral (h : NearLattice Ls S ν) (hL : Tendsto Ls atTop atTop)
    (hk : 0 < k) (hS : ∀ j q, q ∈ S j ↔ ‖momentum (Ls j) q‖ ≤ k) (f : Space d →ᵇ ℝ) :
    Tendsto (fun j => ∫ p, f p ∂ν j) atTop (𝓝 (∫ p, f p ∂ballMeas d k)) := by
  have hν := h.isFiniteMeasure
  have hb := isFiniteMeasure_ballMeas (d := d) k
  let μs : ℕ → FiniteMeasure (Space d) := fun j => ⟨ν j, hν j⟩
  let μ : FiniteMeasure (Space d) := ⟨ballMeas d k, hb⟩
  have h1 : Tendsto μs atTop (𝓝 μ) := by
    rw [FiniteMeasure.tendsto_iff_forall_lintegral_tendsto]
    intro g
    exact h.tendsto_lintegral hL hk hS (ENNReal.continuous_coe.comp g.continuous)
      (M := (nnDist g 0 : ℝ≥0)) ENNReal.coe_ne_top
      fun p => ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound g p)
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h1) f

omit [∀ j, Fact (0 < Ls j)] in
/-- The mass outside the ball tends to zero. -/
theorem NearLattice.tail_le (h : NearLattice Ls S ν)
    (hS : ∀ j q, q ∈ S j ↔ ‖momentum (Ls j) q‖ ≤ k) {j : ℕ} (hj : 1 ≤ Ls j) {r : ℝ} (hr : k ≤ r) :
    ν j {p | r < ‖p‖} ≤ ENNReal.ofReal (Ls j)⁻¹ := by
  have hm : MeasurableSet {p : Space d | r < ‖p‖} :=
    measurableSet_lt measurable_const measurable_norm
  rw [← lintegral_indicator_one hm]
  refine ((h j _).2 1 fun p _ => Set.indicator_le_self' (fun _ _ => zero_le) p).trans ?_
  rw [Finset.sum_eq_zero fun q hq => Set.indicator_of_notMem
    (fun h1 : r < ‖momentum (Ls j) q‖ => absurd ((hS j q).1 hq) (not_le.2 (hr.trans_lt h1))) _,
    zero_add, mul_one]
  exact mul_le_of_le_one_left' (ofReal_inv_pow_le_one hj)

theorem NearLattice.tightDense (h : NearLattice Ls S ν) (hL : Tendsto Ls atTop atTop)
    (hk : 0 < k) (hS : ∀ j q, q ∈ S j ↔ ‖momentum (Ls j) q‖ ≤ k) : TightDense ν := by
  have h1 := h.tendsto_univ hL hk hS
  have hb := isFiniteMeasure_ballMeas (d := d) k
  have hν := h.isFiniteMeasure
  refine ⟨⟨0, ?_⟩, ?_, ?_⟩
  · refine IsTightMeasureSet.subset ?_ (Set.image_subset_range _ _)
    refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with r hr
    refine (Tendsto.limsup_eq ?_).symm
    have h2 : Tendsto (fun j => ENNReal.ofReal (Ls j)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp hL)
      rwa [ENNReal.ofReal_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hL.eventually_ge_atTop 1] with j hj
    exact h.tail_le hS hj hr
  · rw [h1.liminf_eq]
    exact ballMeas_univ_pos hk
  · rw [h1.limsup_eq]
    exact measure_lt_top _ _

theorem NearLattice.not_limitsBlowUp (h : NearLattice Ls S ν) (hL : Tendsto Ls atTop atTop)
    (hk : 0 < k) (hS : ∀ j q, q ∈ S j ↔ ‖momentum (Ls j) q‖ ≤ k) : ¬ LimitsBlowUp ν := fun h1 =>
  not_tailBlowUp_ballMeas (d := d) k
    (h1 id _ strictMono_id (isFiniteMeasure_ballMeas k) (h.tendsto_integral hL hk hS))

/-- The exponential moments below the cutoff `√(log L)` stay bounded. -/
theorem NearLattice.limsup_exp_lt_top (h : NearLattice Ls S ν) (hL : Tendsto Ls atTop atTop)
    (hk : 0 < k) (hS : ∀ j q, q ∈ S j ↔ ‖momentum (Ls j) q‖ ≤ k) {a : ℝ} (ha : 0 < a) :
    limsup (fun j => ∫⁻ p in {p | ‖p‖ ≤ √(Real.log (Ls j))},
      ENNReal.ofReal (Real.exp (a * ‖p‖)) ∂ν j) atTop < ∞ := by
  have hb := isFiniteMeasure_ballMeas (d := d) k
  have h1 := tendsto_lattice_ball (d := d) (f := fun _ => ENNReal.ofReal (Real.exp (a * k)))
    continuous_const ENNReal.ofReal_ne_top (fun _ => le_rfl) hk hL S hS
  have hlim : ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
      ∫⁻ _ in {p : Space d | ‖p‖ ≤ k}, ENNReal.ofReal (Real.exp (a * k)) < ∞ := by
    rw [setLIntegral_const, ball_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)
  obtain ⟨C, hC1, hC2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlim
  refine lt_of_le_of_lt (limsup_le_of_le (a := (C : ℝ≥0∞) + ENNReal.ofReal (Real.exp (a ^ 2 / 4)))
    (h := ?_)) (ENNReal.add_lt_top.2 ⟨hC2, ENNReal.ofReal_lt_top⟩)
  filter_upwards [hL.eventually_ge_atTop 1, h1.eventually_lt_const hC1] with j hj h2
  have hj0 : 0 < Ls j := by linarith
  have hm : MeasurableSet {p : Space d | ‖p‖ ≤ √(Real.log (Ls j))} :=
    measurableSet_le measurable_norm measurable_const
  rw [← lintegral_indicator hm]
  refine ((h j _).2 (ENNReal.ofReal (Real.exp (a * √(Real.log (Ls j))))) fun p _ => ?_).trans ?_
  · refine Set.indicator_apply_le' (fun hp => ?_) (fun _ => zero_le)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hp ha.le))
  · rw [mul_add]
    refine add_le_add (le_trans ?_ h2.le) ?_
    · refine mul_le_mul_right (Finset.sum_le_sum fun q hq => ?_) _
      refine (Set.indicator_le_self _ _ _).trans ?_
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((hS j q).1 hq) ha.le))
    · refine (mul_le_of_le_one_left' (ofReal_inv_pow_le_one hj)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := Real.sq_sqrt (Real.log_nonneg hj)
      have h4 : (Ls j)⁻¹ = Real.exp (-Real.log (Ls j)) := by
        rw [Real.exp_neg, Real.exp_log hj0]
      rw [h4, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [sq_nonneg (√(Real.log (Ls j)) - a / 2)]

theorem NearLattice.not_cutBlowUp (h : NearLattice Ls S ν) (hL : Tendsto Ls atTop atTop)
    (hk : 0 < k) (hS : ∀ j q, q ∈ S j ↔ ‖momentum (Ls j) q‖ ≤ k) : ¬ CutBlowUp ν := by
  intro h1
  have h2 := h1 1 one_pos (fun j => √(Real.log (Ls j)))
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hL))
  exact (h.limsup_exp_lt_top hL hk hS one_pos).ne h2.limsup_eq

/-- The modes in a ball form a finite set. -/
theorem exists_ballModes (L : ℝ) [Fact (0 < L)] (d : ℕ) (k : ℝ) :
    ∃ S : Finset (Mode d), ∀ q, q ∈ S ↔ ‖momentum L q‖ ≤ k := by
  have h := (H.finite_modeSet (d := d) (L := L) (n := 1) k).image fun K => K 0
  refine ⟨h.toFinset, fun q => ?_⟩
  rw [Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨K, hK, rfl⟩
    exact H.mem_modeSet.1 hK 0
  · intro hq
    exact ⟨fun _ => q, H.mem_modeSet.2 fun _ => hq, rfl⟩

/-- **Example with shrinking averaging intervals.** -/
theorem shrinking_interval {R : ℝ} (W : Interaction d R) (hL : Tendsto Ls atTop atTop)
    (hk : 0 < k) :
    ∃ (Γ : ∀ j, DensityMatrix d (Ls j)) (τ : ℕ → ℝ),
      (∀ j q, (Γ j).N q = if ‖momentum (Ls j) q‖ ≤ k then 1 else 0) ∧
      (∀ j, 0 < τ j ∧ τ j ≤ (Ls j)⁻¹) ∧
      TightDense (fun j => (Γ j).averagedMeasure W 0 (τ j)) ∧
      (∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ j).averagedMeasure W 0 (τ j)) atTop
        (𝓝 (((2 * Real.pi) ^ d)⁻¹ * ∫ p in {p : Space d | ‖p‖ ≤ k}, f p))) ∧
      ¬ LimitsBlowUp (fun j => (Γ j).averagedMeasure W 0 (τ j)) ∧
      (∀ a > 0, limsup (fun j => ∫⁻ p in {p | ‖p‖ ≤ √(Real.log (Ls j))},
        ENNReal.ofReal (Real.exp (a * ‖p‖)) ∂(Γ j).averagedMeasure W 0 (τ j)) atTop < ∞) ∧
      ¬ CutBlowUp (fun j => (Γ j).averagedMeasure W 0 (τ j)) := by
  choose S hS using fun j => exists_ballModes (Ls j) d k
  choose Γ hΓ using fun j => exists_slater_state (Ls j) (S j)
  have hpos : ∀ j, 0 < (Ls j)⁻¹ := fun j => inv_pos.2 Fact.out
  choose τ h0 h1 h2 using fun j => exists_short_average W (hΓ j) (hpos j)
  have h : NearLattice Ls S fun j => (Γ j).averagedMeasure W 0 (τ j) := h2
  refine ⟨Γ, τ, fun j q => ?_, fun j => ⟨h0 j, h1 j⟩, h.tightDense hL hk hS, fun f => ?_,
    h.not_limitsBlowUp hL hk hS, fun a ha => h.limsup_exp_lt_top hL hk hS ha,
    h.not_cutBlowUp hL hk hS⟩
  · rw [hΓ]
    simp only [hS]
  · have h3 := h.tendsto_integral hL hk hS f
    rwa [ballMeas, integral_smul_measure, ENNReal.toReal_ofReal (by
      have := Real.pi_pos; positivity), smul_eq_mul] at h3

end NYMomentum.M

end
