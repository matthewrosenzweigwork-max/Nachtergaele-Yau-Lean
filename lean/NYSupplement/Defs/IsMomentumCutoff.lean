module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convolution
public import NYMomentum.Defs.Space

/-!
# `IsMomentumCutoff`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

@[expose] public noncomputable section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- `H = ĥ_M`: equal to 1 for `|p| ≤ M` and to 0 for `|p| ≥ 2M`. The source calls `h_M` smooth,
which is automatic; smoothness of `ĥ_M` is an assumption made here. -/
structure IsMomentumCutoff (M : ℝ) (H : Space d → ℂ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H
  one : ∀ p, ‖p‖ ≤ M → H p = 1
  zero : ∀ p, 2 * M ≤ ‖p‖ → H p = 0

end NYSupplement

end
