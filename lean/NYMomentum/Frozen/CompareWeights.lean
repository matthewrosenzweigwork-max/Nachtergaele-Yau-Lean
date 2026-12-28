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
public import NYMomentum.Provider.CompareWeights

/-!
# `compare_weights`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 244-248.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- (1.9) (l. 244-248). `e^{a|p|} ≤ e^{a²/(4c)} e^{c|p|²}`. -/
theorem compare_weights {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (p : Space d) :
    Real.exp (a * ‖p‖) ≤ Real.exp (a ^ 2 / (4 * c)) * Real.exp (c * ‖p‖ ^ 2) :=
  by exact NYMomentum.Provider.compare_weights ha hc p

end NYMomentum

end
