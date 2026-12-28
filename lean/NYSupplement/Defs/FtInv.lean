module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convolution
public import NYMomentum.Defs.Space

/-!
# `ftInv`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

@[expose] public noncomputable section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- The inverse of `ft`: `(2π)^{-d} ∫ e^{ip·x} F(p) dp`. -/
def ftInv (F : Space d → ℂ) (x : Space d) : ℂ :=
  (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * ∫ p, Complex.exp (Complex.I * ((⟪p, x⟫_ℝ : ℝ) : ℂ)) * F p

end NYSupplement

end
