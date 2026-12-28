module

public import NYSupplement.Lib.Bound

/-! Proof of `cutoff_bound_scaled`. -/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement.Provider

open NYMomentum

variable {d : ℕ}

/-- Proof of `NYSupplement.cutoff_bound_scaled`: NY, p. 20, property 1 for `|p| ≥ 2M`. -/
theorem cutoff_bound_scaled {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ)
    {K : NNReal} (hK : LipschitzWith K χ) {M : ℝ} (hM : 0 < M) (hKM : K * seedMoment g ≤ M) {p : Space d} (hp : 2 * M ≤ ‖p‖) :
    ‖ft (nyCutoff g (scaled χ M) M) p‖ ≤ Real.exp (-M ^ 2) :=
  NYSupplement.bound_scaled hg hχ hK hM hKM hp

end NYSupplement.Provider

end
