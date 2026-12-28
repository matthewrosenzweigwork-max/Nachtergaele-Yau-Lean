module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convolution
public import NYMomentum.Defs.Space

/-!
# `ft`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

@[expose] public noncomputable section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- `f̂(p) = ∫ e^{-ip·x} f(x) dx`. The source states no convention; for given `ĥ_M`, `φ̂_M` does not
depend on the constant in front of the integral. -/
def ft (f : Space d → ℂ) (p : Space d) : ℂ :=
  ∫ x, Complex.exp (-(Complex.I * ((⟪p, x⟫_ℝ : ℝ) : ℂ))) * f x

end NYSupplement

end
