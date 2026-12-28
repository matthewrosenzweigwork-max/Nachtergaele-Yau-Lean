module

public import NYSupplement.Lib.Bound

/-! Proof of `cutoff_bound`. -/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement.Provider

open NYMomentum

variable {d : ℕ}

/-- Proof of `NYSupplement.cutoff_bound`: NY, p. 20, property 1 for `|p| ≥ 2M`. -/
theorem cutoff_bound {g : Space d → ℂ} (hg : IsSeed g) {M : ℝ} {H : Space d → ℂ} (hH : IsMomentumCutoff M H)
    {K : NNReal} (hK : LipschitzWith K H) {p : Space d} (hp : 2 * M ≤ ‖p‖) :
    ‖ft (nyCutoff g H M) p‖ ≤ K * seedMoment g * Real.exp (-M ^ 2) :=
  NYSupplement.bound hg hH hK hp

end NYSupplement.Provider

end
