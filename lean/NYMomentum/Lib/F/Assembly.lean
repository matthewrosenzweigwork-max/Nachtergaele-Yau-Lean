module

public import NYMomentum.Defs.DensityMatrixAveragedMeasure
public import NYMomentum.Defs.IteratedBlowUp
public import NYMomentum.Defs.LimitsBlowUp
public import NYMomentum.Lib.F.ExistsMollifier
public import NYMomentum.Lib.F.Moments
public import NYMomentum.Lib.F.Tail

/-!
# Assembly of t:large and its corollaries

The lemmas `..._of_limitData` assume the first half of the proof of t:large (tex 1417-1719), the existence of limit data for every weak limit
point, as an explicit hypothesis. It is proved in `NYMomentum.Lib.E.LimitData`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.F

open Shared

variable {d : ℕ} {R : ℝ}

/-- (eq:limtail) at all limit points of a sequence. -/
theorem limitsBlowUp_of_limitData (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (φ : Mollifier d) {μ : ℕ → Measure (Space d)}
    (hE : ∀ (s : ℕ → ℕ) (ν : Measure (Space d)) [IsFiniteMeasure ν], StrictMono s →
      (∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂μ (s j)) atTop (𝓝 (∫ p, f p ∂ν))) → Nonempty (LimitData W φ ν)) :
    LimitsBlowUp μ := by
  intro s ν hs hν hw
  obtain ⟨D⟩ := hE s ν hs hw
  exact tailBlowUp_of_limitData hd W hW φ ν D

section Averaged

variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (W : Interaction d R) (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ)

/-- The conclusion of t:large from (eq:limtail) at all limit points. -/
theorem t_large_of_limitsBlowUp (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j))
    (hl : LimitsBlowUp fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) :
    LimitsBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) ∧
    CutBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) ∧
    ∀ (φ : ℕ → ℕ) (ν : Measure (Space d)), StrictMono φ → IsFiniteMeasure ν →
      (∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ (φ j)).averagedMeasure W (t₀ (φ j)) (τ (φ j)))
        atTop (𝓝 (∫ p, f p ∂ν))) →
      ∀ a > 0, ∫⁻ p, ENNReal.ofReal (Real.exp (a * ‖p‖)) ∂ν = ∞ :=
  ⟨hl, cutBlowUp_of_limitsBlowUp h hl, fun φ ν hφ hν hw _ ha => lintegral_exp_eq_top_of_tailBlowUp (hl φ ν hφ hν hw) ha⟩

/-- (2756-2764) from (eq:limtail) at all limit points -/
theorem cutoff_liminf_of_limitsBlowUp (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j))
    (hl : LimitsBlowUp fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) (s : ℕ → ℕ) (hs : StrictMono s) (ν : Measure (Space d))
    [hν : IsFiniteMeasure ν]
    (hw : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p
      ∂(Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j))) atTop (𝓝 (∫ p, f p ∂ν))) :
    ∀ b > 0, Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) *
      liminf (fun j => (Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j)) {p | M < ‖p‖}) atTop)
        atTop (𝓝 ∞) := fun _ hb =>
  tendsto_exp_mul_liminf_of_tailBlowUp (μ := fun j => (Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j))) hw
    (hs.tendsto_atTop.eventually (eventually_isFiniteMeasure h)) (hl s ν hs hν hw) hb

/-- (2771-2783) from (eq:limtail) at all limit points -/
theorem cutoff_weight_of_limitsBlowUp (hl : LimitsBlowUp fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) (s : ℕ → ℕ)
    (hs : StrictMono s) (ν : Measure (Space d)) [hν : IsFiniteMeasure ν]
    (hw : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p
      ∂(Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j))) atTop (𝓝 (∫ p, f p ∂ν)))
    (φ : ℝ → Space d → ℂ) (hφ : ∀ M p, 2 * M ≤ ‖p‖ → ‖φ M p‖ ≤ Real.exp (-M ^ 2)) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (‖1 - φ M p‖ * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) ∧
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (|1 - ‖φ M p‖ ^ 2| * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) :=
  cutoff_weight_of_tailBlowUp (hl s ν hs hν hw) φ hφ j hb

/-- c:iterated for the averaged measures from (eq:limtail) at all limit points -/
theorem c_iterated_large_of_limitsBlowUp (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j))
    (hl : LimitsBlowUp fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) :
    IteratedBlowUp fun j => (Γ j).averagedMeasure W (t₀ j) (τ j) :=
  iteratedBlowUp_of_limitsBlowUp h hl

/-- (eq:limtail) at all limit points of the averaged measures, from the existence of limit data. -/
theorem limitsBlowUp_averaged_of_limitData (hd : 1 ≤ d) (hW : W.toFun ≠ 0)
    (hE : ∀ (s : ℕ → ℕ) (ν : Measure (Space d)) [IsFiniteMeasure ν] (φ : Mollifier d), StrictMono s →
      (∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j))) atTop
        (𝓝 (∫ p, f p ∂ν))) → Nonempty (LimitData W φ ν)) :
    LimitsBlowUp fun j => (Γ j).averagedMeasure W (t₀ j) (τ j) := by
  obtain ⟨φ⟩ := nonempty_mollifier d
  exact limitsBlowUp_of_limitData hd W hW φ fun s ν _ hs hw => hE s ν φ hs hw

end Averaged

end NYMomentum.F

end
