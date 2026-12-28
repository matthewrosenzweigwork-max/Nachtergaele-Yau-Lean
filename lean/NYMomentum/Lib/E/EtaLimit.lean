module

public import NYMomentum.Lib.E.FiniteVolume
public import NYMomentum.Lib.E.Static
public import NYMomentum.Lib.E.TermLimit

/-!
# The limit equation

The approximate equation in finite volume passes to the limit of infinite volume at a fixed scale of
the mollifier; then the scale of the mollifier and the auxiliary parameter vanish.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {R : ℝ}

/-- The error density is integrable for finite measures. -/
theorem integrable_eD (φ : Mollifier d) (η : ℝ) {δ : ℝ} (hδ : 0 < δ) (μ : Measure (Space d))
    [IsFiniteMeasure μ] : Integrable (eD φ η δ) μ :=
  Integrable.of_bound (continuous_eD φ η δ).aestronglyMeasurable (2 * δ + δ⁻¹ * 4)
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (eD_nonneg φ η hδ p)]; exact eD_le φ η hδ p)

/-- The error vanishes with the scale of the mollifier, up to the auxiliary parameter. -/
theorem tendsto_integral_eD (φ : Mollifier d) {δ : ℝ} (hδ : 0 < δ) (μ : Measure (Space d))
    [IsFiniteMeasure μ] : Tendsto (fun η : {η : ℝ // 0 < η} => ∫ p, eD φ η δ p ∂μ)
      (comap Subtype.val (𝓝 0)) (𝓝 (2 * δ * μ.real Set.univ)) := by
  have h : Tendsto (fun η : {η : ℝ // 0 < η} => ∫ p, eD φ η δ p ∂μ)
      (comap Subtype.val (𝓝 0)) (𝓝 (∫ _, 2 * δ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * δ + δ⁻¹ * 4)
      (Eventually.of_forall fun η => (continuous_eD φ η δ).aestronglyMeasurable)
      (Eventually.of_forall fun η => ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (eD_nonneg φ η hδ p)]; exact eD_le φ η hδ p)
      (integrable_const _) (ae_of_all _ fun p => ?_)
    have h1 : Tendsto (fun η : {η : ℝ // 0 < η} => mh φ η p) (comap Subtype.val (𝓝 0)) (𝓝 1) :=
      (tendsto_mh φ p).comp tendsto_comap
    have h2 := (((h1.const_sub 1).norm.pow 2).const_mul δ⁻¹).const_add (2 * δ)
    simpa [eD] using h2
  rw [integral_const, smul_eq_mul, mul_comm] at h
  exact h

/-- **The equation at a fixed scale.** -/
theorem weakL_bound {θ θp θm : Word d → ℂ} {W : Interaction d R} {φ : Mollifier d}
    {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)]
    {Γ Γp Γm : ∀ j, DensityMatrix d (Ls j)}
    (hθ : ∀ w, Tendsto (fun j => (Γ j).avgWord w) atTop (𝓝 (θ w)))
    (hθp : ∀ w, Tendsto (fun j => (Γp j).avgWord w) atTop (𝓝 (θp w)))
    (hθm : ∀ w, Tendsto (fun j => (Γm j).avgWord w) atTop (𝓝 (θm w)))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) {μ : Measure (Space d)} [IsFiniteMeasure μ]
    (hfin : ∀ᶠ j in atTop, IsFiniteMeasure (Γ j).momentumMeasure)
    (hμ : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ j).momentumMeasure) U
      (𝓝 (∫ p, f p ∂μ)))
    {x : ℕ → ℝ} {ℓ : ℝ} (hx : Tendsto x U (𝓝 ℓ)) (f₁ f₂ g₁ g₂ : CcSmooth d) {C : ℝ} (hC : 0 ≤ C)
    {η : {η : ℝ // 0 < η}} {δ : ℝ} (hδ : 0 < δ)
    (hest : ∀ᶠ j in atTop, ‖weakL (Γ j).avgWord W φ η f₁ f₂ g₁ g₂ -
        Complex.I * ((2 * x j : ℝ) : ℂ) *
          (pairFn (Γm j).avgWord f₁.toCc f₂.toCc g₁.toCc g₂.toCc -
            pairFn (Γp j).avgWord f₁.toCc f₂.toCc g₁.toCc g₂.toCc)‖ₑ ≤
        ENNReal.ofReal C * (ENNReal.ofReal δ +
          ∫⁻ p, ENNReal.ofReal (eD φ η δ p) ∂(Γ j).momentumMeasure)) :
    ‖weakL θ W φ η f₁ f₂ g₁ g₂ - Complex.I * ((2 * ℓ : ℝ) : ℂ) *
          (pairFn θm f₁.toCc f₂.toCc g₁.toCc g₂.toCc -
            pairFn θp f₁.toCc f₂.toCc g₁.toCc g₂.toCc)‖ ≤ C * (δ + ∫ p, eD φ η δ p ∂μ) := by
  have h1 : Tendsto (fun j => weakL (Γ j).avgWord W φ η f₁ f₂ g₁ g₂) atTop
      (𝓝 (weakL θ W φ η f₁ f₂ g₁ g₂)) :=
    ((tendsto_kinTerm hθ f₁ f₂ g₁ g₂).add ((tendsto_pairTerm hθ W φ η _ _ _ _).sub
      ((Complex.continuous_conj.tendsto _).comp (tendsto_pairTerm hθ W φ η _ _ _ _)))).add
      ((tendsto_thirdTerm hθ W φ η _ _ _ _).sub
      ((Complex.continuous_conj.tendsto _).comp (tendsto_thirdTerm hθ W φ η _ _ _ _)))
  have h2 : Tendsto (fun j => ((2 * x j : ℝ) : ℂ)) U (𝓝 ((2 * ℓ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hx.const_mul 2)
  have h3 := ((h1.mono_left hU).sub ((h2.const_mul Complex.I).mul
    (((hθm [(true, g₁.toCc), (true, g₂.toCc), (false, f₂.toCc), (false, f₁.toCc)]).mono_left hU).sub
      ((hθp [(true, g₁.toCc), (true, g₂.toCc), (false, f₂.toCc),
        (false, f₁.toCc)]).mono_left hU)))).norm
  let e : Space d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (eD φ η δ)
    (continuous_eD φ η δ) (2 * δ + δ⁻¹ * 4) fun p => by
      rw [Real.norm_of_nonneg (eD_nonneg φ η hδ p)]; exact eD_le φ η hδ p
  have h4 := ((hμ e).const_add δ).const_mul C
  refine le_of_tendsto_of_tendsto h3 h4 (hU ?_)
  filter_upwards [hest, hfin] with j hj _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_eD φ η hδ _)
    (ae_of_all _ fun p => eD_nonneg φ η hδ p), ← ENNReal.ofReal_add hδ.le
    (integral_nonneg fun p => eD_nonneg φ η hδ p), ← ENNReal.ofReal_mul hC, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (add_nonneg hδ.le
      (integral_nonneg fun p => eD_nonneg φ η hδ p)))] at hj
  exact hj

/-- **The equation in the limit of vanishing scale.** -/
theorem tendsto_weakL {θ : Word d → ℂ} {W : Interaction d R} {φ : Mollifier d}
    {μ : Measure (Space d)} [IsFiniteMeasure μ] {f₁ f₂ g₁ g₂ : CcSmooth d} {T : ℂ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ (η : {η : ℝ // 0 < η}) (δ : ℝ), 0 < δ →
      ‖weakL θ W φ η f₁ f₂ g₁ g₂ - T‖ ≤ C * (δ + ∫ p, eD φ η δ p ∂μ)) :
    Tendsto (fun η : {η : ℝ // 0 < η} => weakL θ W φ η f₁ f₂ g₁ g₂) (comap Subtype.val (𝓝 0))
      (𝓝 T) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M := μ.real Set.univ
  have hM : 0 ≤ M := measureReal_nonneg
  set δ : ℝ := ε / (2 * (C * (1 + 2 * M) + 1))
  have hδ : 0 < δ := by positivity
  have h1 := ((tendsto_integral_eD φ hδ μ).const_add δ).const_mul C
  have h2 : C * (δ + 2 * δ * M) < ε := by
    have h3 : C * (δ + 2 * δ * M) = C * (1 + 2 * M) * δ := by ring
    have h4 : (2 * (C * (1 + 2 * M) + 1)) * δ = ε := mul_div_cancel₀ _ (by positivity)
    rw [h3]
    nlinarith [mul_nonneg (mul_nonneg hC (by positivity : 0 ≤ 1 + 2 * M)) hδ.le]
  filter_upwards [h1.eventually (gt_mem_nhds h2)] with η hη
  rw [dist_eq_norm]
  exact (h η δ hδ).trans_lt hη

end NYMomentum.E

end
