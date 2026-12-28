module

public import NYMomentum.Lib.E.Static

/-!
# The limit data in the static case

Under the hypotheses of `r_static`, every finite weak limit of the momentum measures along a
subsequence admits limit data, with `ℓ = 0` and equal states.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {R : ℝ}

/-- The masses of a tight, dense sequence of measures are eventually finite. -/
theorem eventually_finite {m : ℕ → Measure (Space d)} (h : TightDense m) :
    ∀ᶠ j in atTop, IsFiniteMeasure (m j) := by
  filter_upwards [eventually_lt_of_limsup_lt h.upper] with j hj
  exact ⟨hj⟩

/-- A weak limit of a subsequence of a dense sequence of measures is nonzero. -/
theorem measure_univ_pos {m : ℕ → Measure (Space d)} (h : TightDense m) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) {ν : Measure (Space d)} [IsFiniteMeasure ν]
    (hν : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂m (s j)) atTop (𝓝 (∫ p, f p ∂ν))) :
    0 < ν Set.univ := by
  obtain ⟨c, hc0, hc⟩ := exists_between h.lower
  have h1 : ∀ᶠ j in atTop, c < m (s j) Set.univ := hs.eventually (eventually_lt_of_lt_liminf hc)
  have h2 := hs.eventually (eventually_finite h)
  have h3 := hν (BoundedContinuousFunction.const _ 1)
  have hct : c ≠ ∞ := (hc.trans_le le_top).ne
  have h4 : c.toReal ≤ ∫ p, (BoundedContinuousFunction.const (Space d) (1 : ℝ)) p ∂ν := by
    refine ge_of_tendsto h3 ?_
    filter_upwards [h1, h2] with j hj1 hj2
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hj1.le
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h4
  have h5 : 0 < ν.real Set.univ := (ENNReal.toReal_pos hc0.ne' hct).trans_le h4
  exact (ENNReal.toReal_pos_iff.1 h5).1

/-- **Limit data in the static case.** -/
theorem nonempty_limitData_static (hd : 1 ≤ d) (W : Interaction d R) (Ls : ℕ → ℝ)
    [∀ j, Fact (0 < Ls j)] (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j))
    (h : TightDense fun j => (Γ j).momentumMeasure) (φ : Mollifier d)
    (hlim : ∀ (s : ℕ → ℕ) (θ : Word d → ℂ), StrictMono s →
      (∀ w, Tendsto (fun j => (Γ (s j)).avgWord w) atTop (𝓝 (θ w))) → StaticEquation θ W φ)
    (s : ℕ → ℕ) (hs : StrictMono s) (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (hν : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ (s j)).momentumMeasure) atTop
      (𝓝 (∫ p, f p ∂ν))) :
    Nonempty (LimitData W φ ν) := by
  obtain ⟨r, θ, hr, hθ⟩ := exists_subseq_avgWord (κ := Unit) (Ls := fun j => Ls (s j))
    fun _ j => Γ (s j)
  have hsr : StrictMono (s ∘ r) := hs.comp hr
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hν' : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ (s (r j))).momentumMeasure) atTop
      (𝓝 (∫ p, f p ∂ν)) := fun f => (hν f).comp hr.tendsto_atTop
  obtain ⟨S⟩ := nonempty_limitState hd (Ls := fun j => Ls (s (r j)))
    (hL.comp hsr.tendsto_atTop) (fun j => Γ (s (r j))) U hU (θ := θ ())
    (fun w => (hθ () w).mono_left hU) (μ := ν)
    (hU (hsr.tendsto_atTop.eventually (eventually_finite h))) (fun f => (hν' f).mono_left hU)
  have hE : StaticEquation (θ ()) W φ := hlim (s ∘ r) (θ ()) hsr (hθ ())
  exact ⟨{ θ := θ (), θp := θ (), θm := θ (), μ := ν, μp := ν, μm := ν
           state := S, statep := S, statem := S
           C := 1, C_ne_top := ENNReal.one_ne_top
           dom := by rw [one_smul], domp := by rw [one_smul], domm := by rw [one_smul]
           pos := measure_univ_pos h hs.tendsto_atTop hν
           ℓ := 0, cp := 0, cm := 0
           weak := fun f₁ f₂ g₁ g₂ => by
             have := hE f₁ f₂ g₁ g₂
             simpa only [Complex.ofReal_zero, mul_zero, neg_zero, zero_mul] using this }⟩

end NYMomentum.E

end
