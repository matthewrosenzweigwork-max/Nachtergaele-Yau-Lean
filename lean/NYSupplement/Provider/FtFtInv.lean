module

public import NYSupplement.Lib.Bound

/-! Proof of `ft_ftInv`. -/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement.Provider

open NYMomentum

variable {d : ℕ}

/-- Proof of `NYSupplement.ft_ftInv`: NY, p. 20. -/
theorem ft_ftInv {M : ℝ} {H : Space d → ℂ} (hH : IsMomentumCutoff M H) (p : Space d) : ft (ftInv H) p = H p :=
  NYSupplement.ft_ftInv_of_schwartz hH.hasCompactSupport hH.smooth p

end NYSupplement.Provider

end
