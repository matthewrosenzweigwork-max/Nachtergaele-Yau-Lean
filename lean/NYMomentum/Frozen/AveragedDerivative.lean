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
public import NYMomentum.Provider.AveragedDerivative

/-!
# `averaged_derivative`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 1389-1391.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 5 (l. 1389-1391). The time average of the derivative of a bounded function tends to zero
as the interval grows. -/
theorem averaged_derivative (f f' : ℕ → ℝ → ℂ) (t₀ τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (hf : ∀ j t, HasDerivAt (f j) (f' j t) t) (hf' : ∀ j, Continuous (f' j)) {C : ℝ}
    (hC : ∀ j t, ‖f j t‖ ≤ C) :
    Tendsto (fun j => ((τ j)⁻¹ : ℂ) * ∫ t in (t₀ j)..(t₀ j + τ j), f' j t) atTop (𝓝 0) :=
  by exact NYMomentum.Provider.averaged_derivative f f' t₀ τ hτ hf hf' hC

end NYMomentum

end
