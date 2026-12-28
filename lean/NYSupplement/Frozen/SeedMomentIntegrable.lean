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
public import NYSupplement.Provider.SeedMomentIntegrable

/-!
# `seedMoment_integrable`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- NY, p. 20. The moment in the constant of `cutoff_bound` is a convergent integral. -/
theorem seedMoment_integrable {g : Space d → ℂ} (hg : IsSeed g) : Integrable fun u => ‖u‖ * ‖ft g u‖ ^ 2 :=
  by exact NYSupplement.Provider.seedMoment_integrable hg

end NYSupplement

end
