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
public import NYSupplement.Provider.CutoffBound

/-!
# `cutoff_bound`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- NY, p. 20, property 1 for `|p| ≥ 2M`. `|φ̂_M(p)| ≤ K · m(g) · e^{-M²}` for `|p| ≥ 2M`, if `ĥ_M`
has the Lipschitz constant `K`; `m(g)` is `seedMoment g`. -/
theorem cutoff_bound {g : Space d → ℂ} (hg : IsSeed g) {M : ℝ} {H : Space d → ℂ} (hH : IsMomentumCutoff M H)
    {K : NNReal} (hK : LipschitzWith K H) {p : Space d} (hp : 2 * M ≤ ‖p‖) :
    ‖ft (nyCutoff g H M) p‖ ≤ K * seedMoment g * Real.exp (-M ^ 2) :=
  by exact NYSupplement.Provider.cutoff_bound hg hH hK hp

end NYSupplement

end
