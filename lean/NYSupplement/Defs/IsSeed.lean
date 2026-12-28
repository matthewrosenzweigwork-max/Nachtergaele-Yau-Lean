module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convolution
public import NYMomentum.Defs.Space

/-!
# `IsSeed`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

@[expose] public noncomputable section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- The function `g` of the source: smooth, supported in `|x| ≤ 2`. The printed decay `ĝ(p) ≤ C (1 +
p²)^{-3}` follows, see `seed_decay`. -/
structure IsSeed (g : Space d → ℂ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g
  support : ∀ x, 2 < ‖x‖ → g x = 0

end NYSupplement

end
