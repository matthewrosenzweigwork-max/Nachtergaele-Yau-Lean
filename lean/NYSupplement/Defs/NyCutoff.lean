module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convolution
public import NYMomentum.Defs.Space
public import NYSupplement.Defs.FtInv
public import NYSupplement.Defs.Dilate

/-!
# `nyCutoff`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

@[expose] public noncomputable section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- The cutoff `φ_M = (g_λ * g_λ) h_M`, `λ = e^{M²}`, where `h_M` has the Fourier transform `H =
ĥ_M`. -/
def nyCutoff (g H : Space d → ℂ) (M : ℝ) (x : Space d) : ℂ :=
  (dilate g (Real.exp (M ^ 2)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] dilate g (Real.exp (M ^ 2))) x * ftInv H x

end NYSupplement

end
