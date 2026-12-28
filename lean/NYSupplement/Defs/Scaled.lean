module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convolution
public import NYMomentum.Defs.Space

/-!
# `scaled`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

@[expose] public noncomputable section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- One profile for all `M`: `ĥ_M(p) = χ(p/M)`. -/
def scaled (χ : Space d → ℂ) (M : ℝ) (p : Space d) : ℂ := χ (M⁻¹ • p)

end NYSupplement

end
