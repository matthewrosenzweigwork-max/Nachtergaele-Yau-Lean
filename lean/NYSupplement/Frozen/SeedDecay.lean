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
public import NYSupplement.Provider.SeedDecay

/-!
# `seed_decay`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- NY, p. 20. The decay which the source requires of `ĝ` holds for every smooth `g` supported in
`|x| ≤ 2`. -/
theorem seed_decay {g : Space d → ℂ} (hg : IsSeed g) : ∃ C : ℝ, ∀ p, ‖ft g p‖ ≤ C * ((1 + ‖p‖ ^ 2) ^ 3)⁻¹ :=
  by exact NYSupplement.Provider.seed_decay hg

end NYSupplement

end
