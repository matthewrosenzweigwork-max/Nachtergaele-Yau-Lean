module

public import NYMomentum.Lib.E.EtaLimit
public import NYMomentum.Lib.E.LimitDataStatic
public import NYMomentum.Lib.E.MeasLimit

/-!
# Limit data for time averages

Every weak limit of the averaged measures of a sequence of density matrices with tight and dense
momentum distributions comes with limit data: the states are limits of three time averages, over the
triangular weight and over the two halves of the time interval.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public section

namespace NYMomentum.E

open NYMomentum.Shared

variable {d : ℕ} {R : ℝ}

open Classical in
/-- The time average with a measure that need not be normalized; it is `Γ` unless the measure is a
probability measure. -/
noncomputable def mixD {L : ℝ} [Fact (0 < L)] (κ : Measure ℝ) (Γ : DensityMatrix d L)
    (W : Interaction d R) : DensityMatrix d L :=
  if h : IsProbabilityMeasure κ then @mix d L _ R κ h Γ W else Γ

/-- For probability measures, `mixD` is `mix`. -/
theorem mixD_eq {L : ℝ} [Fact (0 < L)] (κ : Measure ℝ) [h : IsProbabilityMeasure κ]
    (Γ : DensityMatrix d L) (W : Interaction d R) : mixD κ Γ W = mix κ Γ W := by
  unfold mixD
  exact dite_eq_left h

/-- The three time weights on `[a, a + τ]`. -/
noncomputable def wt (a τ : ℝ) : Fin 3 → Measure ℝ :=
  ![tent a (τ / 2), unif a (τ / 2), unif (a + τ / 2) (τ / 2)]

/-- The three time weights are probability measures. -/
theorem isProbabilityMeasure_wt (a : ℝ) {τ : ℝ} (hτ : 0 < τ) (i : Fin 3) :
    IsProbabilityMeasure (wt a τ i) := by
  have h : 0 < τ / 2 := by positivity
  fin_cases i
  exacts [isProbabilityMeasure_tent a h, isProbabilityMeasure_unif a h,
    isProbabilityMeasure_unif _ h]

/-- The three time weights are dominated by the Lebesgue measure. -/
theorem wt_le (a : ℝ) {τ : ℝ} (hτ : 0 < τ) (i : Fin 3) :
    wt a τ i ≤ ENNReal.ofReal (τ / 2)⁻¹ • volume.restrict (Set.Icc a (a + τ)) := by
  have h : 0 < τ / 2 := by positivity
  fin_cases i
  · have h1 := tent_le a h
    rwa [show 2 * (τ / 2) = τ by ring] at h1
  · exact unif_le (Set.Icc_subset_Icc le_rfl (by linarith))
  · exact unif_le (Set.Icc_subset_Icc (by linarith) (by linarith))

/-- **Limit data for time averages.** -/
theorem nonempty_limitData (hd : 1 ≤ d) (W : Interaction d R) (Ls : ℕ → ℝ)
    [∀ j, Fact (0 < Ls j)] (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j))
    (t₀ τ : ℕ → ℝ) (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j)
    (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) (φ : Mollifier d)
    (s : ℕ → ℕ) (hs : StrictMono s) (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (hν : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p
      ∂(Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j))) atTop (𝓝 (∫ p, f p ∂ν))) :
    Nonempty (LimitData W φ ν) := by
  obtain ⟨τ₀, hτ₀, hτ⟩ := hτ
  obtain ⟨r, θ, hr, hθ⟩ := exists_subseq_avgWord (κ := Fin 3) (Ls := fun j => Ls (s j))
    fun i j => mixD (wt (t₀ (s j)) (τ (s j)) i) (Γ (s j)) W
  have hsr : Tendsto (fun j => s (r j)) atTop atTop := hs.tendsto_atTop.comp hr.tendsto_atTop
  have hν' : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ (s (r j))).averagedMeasure W
      (t₀ (s (r j))) (τ (s (r j)))) atTop (𝓝 (∫ p, f p ∂ν)) := fun f =>
    (hν f).comp hr.tendsto_atTop
  have hτ' : ∀ᶠ j in atTop, τ₀ ≤ τ (s (r j)) := hsr.eventually hτ
  set G : Fin 3 → ∀ j, DensityMatrix d (Ls (s (r j))) := fun i j =>
    mixD (wt (t₀ (s (r j))) (τ (s (r j))) i) (Γ (s (r j))) W
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hdom : ∀ i, ∀ᶠ j in atTop, (G i j).momentumMeasure ≤ (2 : ℝ≥0∞) •
      (Γ (s (r j))).averagedMeasure W (t₀ (s (r j))) (τ (s (r j))) := by
    intro i
    filter_upwards [hτ'] with j hj
    have hp : 0 < τ (s (r j)) := hτ₀.trans_le hj
    have := isProbabilityMeasure_wt (t₀ (s (r j))) hp i
    simp only [G, mixD_eq]
    exact momentumMeasure_mix_le _ _ W _ hp (wt_le _ hp i)
  choose μ hμf hμfin hμ hμν using fun i => exists_limit_of_le h hsr hν' U hU (hdom i)
  have hpos : 0 < μ 0 Set.univ := by
    refine pos_of_mass_eq h hsr U hU (hμfin 0) (hμ 0) ?_
    filter_upwards [hτ'] with j hj
    have hp : 0 < τ (s (r j)) := hτ₀.trans_le hj
    have := isProbabilityMeasure_wt (t₀ (s (r j))) hp 0
    simp only [G, mixD_eq]
    exact mass_mix _ _ W _ hp
  have hS : ∀ i, Nonempty (LimitState (θ i) (μ i)) := fun i =>
    nonempty_limitState hd (Ls := fun j => Ls (s (r j))) (hL.comp hsr) (G i) U hU
      (fun w => (hθ i w).mono_left hU) (hU (hμfin i)) (hμ i)
  obtain ⟨S0⟩ := hS 0
  obtain ⟨S1⟩ := hS 1
  obtain ⟨S2⟩ := hS 2
  -- the limit of the inverse lengths of the time intervals
  obtain ⟨ℓ, -, hℓ⟩ : ∃ ℓ ∈ Set.Icc 0 τ₀⁻¹, Tendsto (fun j => (τ (s (r j)))⁻¹) U (𝓝 ℓ) := by
    refine isCompact_Icc.ultrafilter_le_nhds (U.map fun j => (τ (s (r j)))⁻¹)
      (le_principal_iff.2 (hU ?_))
    filter_upwards [hτ'] with j hj
    exact ⟨inv_nonneg.2 (hτ₀.le.trans hj), inv_anti₀ hτ₀ hj⟩
  refine ⟨{ θ := θ 0, θp := θ 1, θm := θ 2, μ := μ 0, μp := μ 1, μm := μ 2
            state := S0, statep := S1, statem := S2
            C := 2, C_ne_top := by simp
            dom := hμν 0, domp := hμν 1, domm := hμν 2
            pos := hpos, ℓ := ℓ, cp := 2, cm := 2
            weak := fun f₁ f₂ g₁ g₂ => ?_ }⟩
  obtain ⟨C, hC, hfv⟩ := finite_volume W φ f₁ f₂ g₁ g₂
  have hT : -(Complex.I * ℓ) * (((2 : ℝ) : ℂ) * pairFn (θ 1) f₁.toCc f₂.toCc g₁.toCc g₂.toCc -
      ((2 : ℝ) : ℂ) * pairFn (θ 2) f₁.toCc f₂.toCc g₁.toCc g₂.toCc) =
      Complex.I * ((2 * ℓ : ℝ) : ℂ) * (pairFn (θ 2) f₁.toCc f₂.toCc g₁.toCc g₂.toCc -
        pairFn (θ 1) f₁.toCc f₂.toCc g₁.toCc g₂.toCc) := by
    push_cast
    ring
  rw [hT]
  refine tendsto_weakL (μ := μ 0) hC fun η δ hδ => ?_
  obtain ⟨L₀, hfv⟩ := hfv η
  refine weakL_bound (Γ := G 0) (Γp := G 1) (Γm := G 2) (hθ 0) (hθ 1) (hθ 2) U hU (hμfin 0) (hμ 0)
    hℓ f₁ f₂ g₁ g₂ hC hδ ?_
  filter_upwards [hτ', (hL.comp hsr).eventually (eventually_gt_atTop L₀)] with j hj hj'
  have hp : 0 < τ (s (r j)) := hτ₀.trans_le hj
  have i0 : IsProbabilityMeasure (tent (t₀ (s (r j))) (τ (s (r j)) / 2)) :=
    isProbabilityMeasure_wt (t₀ (s (r j))) hp 0
  have i1 : IsProbabilityMeasure (unif (t₀ (s (r j))) (τ (s (r j)) / 2)) :=
    isProbabilityMeasure_wt (t₀ (s (r j))) hp 1
  have i2 : IsProbabilityMeasure (unif (t₀ (s (r j)) + τ (s (r j)) / 2) (τ (s (r j)) / 2)) :=
    isProbabilityMeasure_wt (t₀ (s (r j))) hp 2
  have hG0 : G 0 j = mix (tent (t₀ (s (r j))) (τ (s (r j)) / 2)) (Γ (s (r j))) W :=
    mixD_eq (tent (t₀ (s (r j))) (τ (s (r j)) / 2)) _ W
  have hG1 : G 1 j = mix (unif (t₀ (s (r j))) (τ (s (r j)) / 2)) (Γ (s (r j))) W :=
    mixD_eq (unif (t₀ (s (r j))) (τ (s (r j)) / 2)) _ W
  have hG2 : G 2 j = mix (unif (t₀ (s (r j)) + τ (s (r j)) / 2) (τ (s (r j)) / 2))
      (Γ (s (r j))) W :=
    mixD_eq (unif (t₀ (s (r j)) + τ (s (r j)) / 2) (τ (s (r j)) / 2)) _ W
  have key := hfv (Ls (s (r j))) hj' (Γ (s (r j))) (t₀ (s (r j))) (τ (s (r j)) / 2)
    (by positivity) δ hδ
  have hx : (((τ (s (r j)) / 2 : ℝ)) : ℂ)⁻¹ = ((2 * (τ (s (r j)))⁻¹ : ℝ) : ℂ) := by
    push_cast
    rw [inv_div, div_eq_mul_inv]
  rw [hx] at key
  rw [hG0, hG1, hG2]
  exact key

end NYMomentum.E

end
