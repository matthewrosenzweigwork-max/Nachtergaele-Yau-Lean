module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convolution
public import NYMomentum.Defs.Space
public import NYSupplement.Defs.Ft

/-!
# `seedMoment`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

@[expose] public noncomputable section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- The moment `(2π)^{-d} ∫ |u| |ĝ(u)|² du`. -/
def seedMoment (g : Space d → ℂ) : ℝ := ((2 * Real.pi) ^ d)⁻¹ * ∫ u, ‖u‖ * ‖ft g u‖ ^ 2

end NYSupplement

end
