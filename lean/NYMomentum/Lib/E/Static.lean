module

public import NYMomentum.Defs.StaticEquation
public import NYMomentum.Defs.TightDense
public import NYMomentum.Lib.E.Diagonal
public import NYMomentum.Lib.E.LatticeSum
public import NYMomentum.Lib.E.LimitField
public import NYMomentum.Lib.E.TwoPoint
public import Mathlib.MeasureTheory.Integral.Regular

/-!
# Limit states and limit measures of a sequence of density matrices

If the averaged word functionals and the momentum measures of a sequence of density matrices converge
along an ultrafilter, the limit functional is a limit state in the sense of `LimitState`, with the
limit measure as its two-point measure. This gives the data for the exclusion argument in the
situation of `r_static`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ}

/-- The integral of a nonnegative function against the momentum measure is at most a lattice sum. -/
theorem lintegral_momentumMeasure_le {L : ℝ} [Fact (0 < L)] (Γ : DensityMatrix d L)
    (φ : Space d → ℝ≥0∞) :
    ∫⁻ p, φ p ∂Γ.momentumMeasure ≤ ENNReal.ofReal ((L ^ d)⁻¹) * ∑' k, φ (momentum L k) := by
  rw [DensityMatrix.momentumMeasure, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
  gcongr with k
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  calc ENNReal.ofReal (Γ.N k) * φ (momentum L k) ≤ 1 * φ (momentum L k) := by
        gcongr
        exact ENNReal.ofReal_le_one.2 (N_le_one Γ k)
    _ = _ := one_mul _

/-- **The bound (e:pauli)**: a limit of momentum measures has density at most `(2π)^{-d}`. -/
theorem pauli_of_tendsto {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)] (hL : Tendsto Ls atTop atTop)
    (Γ : ∀ j, DensityMatrix d (Ls j)) {U : Filter ℕ} [NeBot U] (hU : U ≤ atTop)
    {μ : Measure (Space d)} [IsFiniteMeasure μ]
    (hμ : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ j).momentumMeasure) U
      (𝓝 (∫ p, f p ∂μ))) :
    μ ≤ ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume := by
  set c := ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹)
  have h1 : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ → 0 ≤ φ →
      ENNReal.ofReal (∫ p, φ p ∂μ) ≤ c * ∫⁻ x, ENNReal.ofReal (φ x) := by
    intro φ hc hs h0
    obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hs
    let f : Space d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ hc M hM
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp (hμ f)
    refine le_of_tendsto_of_tendsto h2 ((tendsto_lattice_sum hc hs hL).mono_left hU)
      (Eventually.of_forall fun j => ?_)
    refine le_trans ?_ (lintegral_momentumMeasure_le (Γ j) fun p => ENNReal.ofReal (φ p))
    by_cases hi : Integrable φ (Γ j).momentumMeasure
    · exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)).le
    · have : ∫ p, f p ∂(Γ j).momentumMeasure = 0 := integral_undef hi
      simp [this]
  have h2 : ∀ V : Set (Space d), IsOpen V → Bornology.IsBounded V → μ V ≤ c * volume V := by
    intro V hV hVb
    rw [hV.measure_eq_biSup_integral_continuous μ]
    refine iSup_le fun f => iSup_le fun hf => iSup_le fun hf0 => iSup_le fun hfp => iSup_le
      fun hf1 => ?_
    have hs : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact hVb.isCompact_closure fun x hx => ?_
      by_contra h
      exact hx (hf0 fun h' => h (subset_closure h'))
    refine (h1 f hf hs hfp).trans ?_
    gcongr
    rw [← lintegral_indicator_one hV.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_one.2 (hf1 x)
    · have h3 : f x = 0 := hf0 hx
      rw [Set.indicator_of_notMem hx, h3]; simp
  have h3 : ∀ V : Set (Space d), IsOpen V → μ V ≤ c * volume V := by
    intro V hV
    have hm : Monotone fun n : ℕ => V ∩ Metric.ball (0 : Space d) n := fun m n hmn =>
      Set.inter_subset_inter_right _ (Metric.ball_subset_ball (by exact_mod_cast hmn))
    have he : V = ⋃ n : ℕ, V ∩ Metric.ball (0 : Space d) n := by
      rw [← Set.inter_iUnion, Metric.iUnion_ball_nat, Set.inter_univ]
    conv_lhs => rw [he]
    rw [hm.measure_iUnion]
    refine iSup_le fun n => ?_
    refine (h2 _ (hV.inter Metric.isOpen_ball)
      (Metric.isBounded_ball.subset Set.inter_subset_right)).trans ?_
    gcongr
    exact Set.inter_subset_left
  refine Measure.le_iff.2 fun s hs => ?_
  rw [smul_apply, smul_eq_mul, s.measure_eq_iInf_isOpen volume]
  have hc0 : c ≠ 0 := by
    have hp := Real.pi_pos
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  refine le_iInf fun V => ?_
  rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hV => ?_
  rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  exact le_iInf fun hVo => (measure_mono hV).trans (h3 V hVo)

/-- Weak convergence, tested on bounded continuous complex functions. -/
theorem tendsto_integral_complex {U : Filter ℕ} {μs : ℕ → Measure (Space d)} {μ : Measure (Space d)}
    [IsFiniteMeasure μ] (hfin : ∀ᶠ j in U, IsFiniteMeasure (μs j))
    (hμ : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂μs j) U (𝓝 (∫ p, f p ∂μ)))
    {F : Space d → ℂ} (hF : Continuous F) {M : ℝ} (hM : ∀ p, ‖F p‖ ≤ M) :
    Tendsto (fun j => ∫ p, F p ∂μs j) U (𝓝 (∫ p, F p ∂μ)) := by
  let f1 : Space d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun p => (F p).re)
    (Complex.continuous_re.comp hF) M fun p => (Complex.abs_re_le_norm _).trans (hM p)
  let f2 : Space d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun p => (F p).im)
    (Complex.continuous_im.comp hF) M fun p => (Complex.abs_im_le_norm _).trans (hM p)
  have key : ∀ ν : Measure (Space d), IsFiniteMeasure ν →
      ((∫ p, f1 p ∂ν : ℝ) : ℂ) + ((∫ p, f2 p ∂ν : ℝ) : ℂ) * Complex.I = ∫ p, F p ∂ν := by
    intro ν _
    exact integral_re_add_im (Integrable.of_bound hF.aestronglyMeasurable M (ae_of_all _ hM))
  have h1 := (Complex.continuous_ofReal.tendsto _).comp (hμ f1)
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp (hμ f2)).mul_const Complex.I
  have h3 := h1.add h2
  rw [key μ inferInstance] at h3
  refine h3.congr' ?_
  filter_upwards [hfin] with j hj
  exact key (μs j) hj

/-- The support of a function in `Cc d` lies in all large cubes. -/
theorem eventually_support_subset_cube {Ls : ℕ → ℝ} (hL : Tendsto Ls atTop atTop) (f : Cc d) :
    ∀ᶠ j in atTop, Function.support f.1 ⊆ cube d (Ls j) := by
  obtain ⟨R, hR⟩ := f.2.2.isCompact.isBounded.subset_closedBall (0 : Space d)
  filter_upwards [hL.eventually_gt_atTop (2 * R)] with j hj x hx
  refine mem_cube_of_norm_lt ?_
  have := hR (subset_tsupport _ hx)
  rw [mem_closedBall_zero_iff] at this
  linarith

/-- **Limit states.** A limit of the averaged word functionals of a sequence of density matrices
whose momentum measures converge weakly to `μ` is a limit state with two-point measure `μ`. -/
theorem nonempty_limitState (hd : 1 ≤ d) {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)]
    (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j)) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) {θ : Word d → ℂ}
    (hθ : ∀ w, Tendsto (fun j => (Γ j).avgWord w) U (𝓝 (θ w)))
    {μ : Measure (Space d)} [IsFiniteMeasure μ]
    (hfin : ∀ᶠ j in (U : Filter ℕ), IsFiniteMeasure (Γ j).momentumMeasure)
    (hμ : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ j).momentumMeasure) U
      (𝓝 (∫ p, f p ∂μ))) :
    Nonempty (LimitState θ μ) := by
  obtain ⟨H, i1, i2, i3, Ω, a, hΩ, h2, h3, h4⟩ := exists_limit_space hd hL Γ U hU hθ
  refine ⟨{ H := H, Ω := Ω, a := a, norm_Ω := hΩ, car := h2, car_ann := h3, word := h4,
            pauli := pauli_of_tendsto hL Γ hU hμ, two_point := fun f g => ?_ }⟩
  have h5 : ⟪a (ccLp f) Ω, a (ccLp g) Ω⟫_ℂ = θ [(true, f), (false, g)] := by
    rw [h4]
    change _ = ⟪Ω, (a (ccLp f)).adjoint (a (ccLp g) Ω)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
  rw [h5]
  refine tendsto_nhds_unique (hθ _) ?_
  have h6 : Tendsto (fun j => ∫ p, hat f.1 p * conj (hat g.1 p) ∂(Γ j).momentumMeasure) U
      (𝓝 (∫ p, hat f.1 p * conj (hat g.1 p) ∂μ)) := by
    refine tendsto_integral_complex hfin hμ (M := (∫ x, ‖f.1 x‖) * ∫ x, ‖g.1 x‖) ?_ fun p => ?_
    · exact (continuous_hat f).mul (Complex.continuous_conj.comp (continuous_hat g))
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (norm_hat_le f p) (norm_hat_le g p) (norm_nonneg _)
        ((norm_nonneg _).trans (norm_hat_le f p))
  refine h6.congr' ?_
  filter_upwards [hfin, hU (eventually_support_subset_cube hL f),
    hU (eventually_support_subset_cube hL g)] with j h7 h8 h9
  exact (avgWord_two_point (Γ j) f g h8 h9).symm

end NYMomentum.E

end
