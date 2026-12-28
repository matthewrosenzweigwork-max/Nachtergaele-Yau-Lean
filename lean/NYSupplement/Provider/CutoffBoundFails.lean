module

public import NYSupplement.Lib.Fails

/-! Proof of `cutoff_bound_fails`. -/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement.Provider

open NYMomentum

variable {d : ℕ}

/-- Proof of `NYSupplement.cutoff_bound_fails`: NY, p. 20, property 1 for `|p| ≥ 2M`. -/
theorem cutoff_bound_fails (hd : 1 ≤ d) {g : Space d → ℂ} (hg : IsSeed g) (hr : ∀ x, (g x).im = 0) (he : ∀ x, g (-x) = g x) (h0 : g ≠ 0) :
    ∃ c > 0, ∃ M₀ > 0, ∀ M ≥ M₀, Real.exp (-M ^ 2) < c ∧ ∃ H : Space d → ℂ, IsMomentumCutoff M H ∧
      (∀ p, (H p).im = 0 ∧ 0 ≤ (H p).re ∧ (H p).re ≤ 1) ∧ ∃ p, ‖p‖ = 2 * M ∧ c ≤ ‖ft (nyCutoff g H M) p‖ :=
  NYSupplement.fails hd hg hr he h0

end NYSupplement.Provider

end
