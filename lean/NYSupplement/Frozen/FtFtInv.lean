module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convolution
public import NYMomentum.Defs.Space
public import NYSupplement.Defs.Ft
public import NYSupplement.Defs.FtInv
public import NYSupplement.Defs.Dilate
public import NYSupplement.Defs.IsSeed
public import NYSupplement.Defs.IsMomentumCutoff
public import NYSupplement.Defs.NyCutoff
public import NYSupplement.Defs.Scaled
public import NYSupplement.Defs.SeedMoment
public import NYSupplement.Provider.FtFtInv

/-!
# `ft_ftInv`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- NY, p. 20. The function `h_M = ftInv ĥ_M` has the Fourier transform `ĥ_M`. -/
theorem ft_ftInv {M : ℝ} {H : Space d → ℂ} (hH : IsMomentumCutoff M H) (p : Space d) : ft (ftInv H) p = H p :=
  by exact NYSupplement.Provider.ft_ftInv hH p

end NYSupplement

end
