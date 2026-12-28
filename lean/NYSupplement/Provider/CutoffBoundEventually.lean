module

public import NYSupplement.Lib.Bound

/-! Proof of `cutoff_bound_eventually`. -/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement.Provider

open NYMomentum

variable {d : ℕ}

/-- Proof of `NYSupplement.cutoff_bound_eventually`: NY, p. 20, property 1 for `|p| ≥ 2M`. -/
theorem cutoff_bound_eventually {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) :
    ∃ M₀ > 0, ∀ M ≥ M₀, IsMomentumCutoff M (scaled χ M) ∧
      ∀ p, 2 * M ≤ ‖p‖ → ‖ft (nyCutoff g (scaled χ M) M) p‖ ≤ Real.exp (-M ^ 2) :=
  NYSupplement.bound_eventually hg hχ

end NYSupplement.Provider

end
