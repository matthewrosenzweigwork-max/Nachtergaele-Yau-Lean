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
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.InteractionPeriodic
public import NYMomentum.Defs.Rep
public import NYMomentum.Defs.Torus
public import NYMomentum.Provider.PeriodicEq

/-!
# `periodic_eq`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 203-204.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 1.1 (l. 203-204). If `L > 2R`, the periodization `W_L` agrees with `W` on the centred
cube. -/
theorem periodic_eq (W : Interaction d R) (hL : 2 * R < L) (x : Torus d L) :
    W.periodic L x = W.toFun (rep x) :=
  by exact NYMomentum.Provider.periodic_eq W hL x

end NYMomentum

end
