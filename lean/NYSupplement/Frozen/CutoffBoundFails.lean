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
public import NYSupplement.Provider.CutoffBoundFails

/-!
# `cutoff_bound_fails`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- NY, p. 20, property 1 for `|p| ≥ 2M`. The construction alone does not give the printed bound:
for every real even `g ≠ 0` there is `c > 0` such that for every large `M` some admissible smooth
`ĥ_M` with values in `[0, 1]` has `|φ̂_M(p)| ≥ c > e^{-M²}` at a point with `|p| = 2M`. -/
theorem cutoff_bound_fails (hd : 1 ≤ d) {g : Space d → ℂ} (hg : IsSeed g) (hr : ∀ x, (g x).im = 0) (he : ∀ x, g (-x) = g x) (h0 : g ≠ 0) :
    ∃ c > 0, ∃ M₀ > 0, ∀ M ≥ M₀, Real.exp (-M ^ 2) < c ∧ ∃ H : Space d → ℂ, IsMomentumCutoff M H ∧
      (∀ p, (H p).im = 0 ∧ 0 ≤ (H p).re ∧ (H p).re ≤ 1) ∧ ∃ p, ‖p‖ = 2 * M ∧ c ≤ ‖ft (nyCutoff g H M) p‖ :=
  by exact NYSupplement.Provider.cutoff_bound_fails hd hg hr he h0

end NYSupplement

end
