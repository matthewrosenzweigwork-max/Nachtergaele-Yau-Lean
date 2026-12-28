module

public import NYSupplement.Lib.Bound

/-! Proof of `seed_decay`. -/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement.Provider

open NYMomentum

variable {d : ℕ}

/-- Proof of `NYSupplement.seed_decay`: NY, p. 20. -/
theorem seed_decay {g : Space d → ℂ} (hg : IsSeed g) : ∃ C : ℝ, ∀ p, ‖ft g p‖ ≤ C * ((1 + ‖p‖ ^ 2) ^ 3)⁻¹ :=
  NYSupplement.decay hg

end NYSupplement.Provider

end
