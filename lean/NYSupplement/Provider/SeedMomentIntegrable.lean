module

public import NYSupplement.Lib.Bound

/-! Proof of `seedMoment_integrable`. -/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement.Provider

open NYMomentum

variable {d : ℕ}

/-- Proof of `NYSupplement.seedMoment_integrable`: NY, p. 20. -/
theorem seedMoment_integrable {g : Space d → ℂ} (hg : IsSeed g) : Integrable fun u => ‖u‖ * ‖ft g u‖ ^ 2 :=
  NYSupplement.moment_integrable hg

end NYSupplement.Provider

end
