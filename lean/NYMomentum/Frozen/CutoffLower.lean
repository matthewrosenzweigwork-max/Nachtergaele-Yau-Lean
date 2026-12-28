module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Space
public import NYMomentum.Provider.CutoffLower

/-!
# `cutoff_lower`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2775-2781.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- Section 7.3 (l. 2775-2781). The two lower bounds for the cutoff error, for every function with
`|φ̂(p)| ≤ e^{-M²}` for `|p| ≥ 2M` and every power `|p|^j`. -/
theorem cutoff_lower (ν : Measure (Space d)) (φ : Space d → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ p, 2 * M ≤ ‖p‖ → ‖φ p‖ ≤ Real.exp (-M ^ 2)) (j : ℕ) :
    ENNReal.ofReal ((1 - Real.exp (-M ^ 2)) * (2 * M) ^ j) * ν {p | 2 * M < ‖p‖} ≤
      ∫⁻ p, ENNReal.ofReal (‖1 - φ p‖ * ‖p‖ ^ j) ∂ν ∧
    ENNReal.ofReal ((1 - Real.exp (-2 * M ^ 2)) * (2 * M) ^ j) * ν {p | 2 * M < ‖p‖} ≤
      ∫⁻ p, ENNReal.ofReal (|1 - ‖φ p‖ ^ 2| * ‖p‖ ^ j) ∂ν :=
  by exact NYMomentum.Provider.cutoff_lower ν φ hM hφ j

end NYMomentum

end
