module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convolution
public import NYMomentum.Defs.Space

/-!
# `dilate`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

@[expose] public noncomputable section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- `g_λ(x) = λ^{-d/2} g(x/λ)`; Nachtergaele and Yau have `d = 3`. -/
def dilate (g : Space d → ℂ) (lam : ℝ) (x : Space d) : ℂ :=
  ((lam ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * g (lam⁻¹ • x)

end NYSupplement

end
