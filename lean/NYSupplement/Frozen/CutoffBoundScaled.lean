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
public import NYSupplement.Provider.CutoffBoundScaled

/-!
# `cutoff_bound_scaled`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- NY, p. 20, property 1 for `|p| ≥ 2M`. The printed bound `|φ̂_M(p)| ≤ e^{-M²}` for `ĥ_M(p) =
χ(p/M)` and every `M > 0` with `M ≥ Lip(χ) · m(g)`. -/
theorem cutoff_bound_scaled {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ)
    {K : NNReal} (hK : LipschitzWith K χ) {M : ℝ} (hM : 0 < M) (hKM : K * seedMoment g ≤ M) {p : Space d} (hp : 2 * M ≤ ‖p‖) :
    ‖ft (nyCutoff g (scaled χ M) M) p‖ ≤ Real.exp (-M ^ 2) :=
  by exact NYSupplement.Provider.cutoff_bound_scaled hg hχ hK hM hKM hp

end NYSupplement

end
