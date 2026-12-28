module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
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
public import NYMomentum.Defs.Decomposition
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Space
public import NYMomentum.Provider.StableOfDecomposition

/-!
# `stable_of_decomposition`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 1930-1932.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Section 6.1 (l. 1930-1932). The decomposition (6.15) implies stability (6.1) with `B = W₁(0)/2`.
-/
theorem stable_of_decomposition (W : Interaction d R) (D : Decomposition W) (n : ℕ)
    (x : Fin n → Space d) :
    -(D.W₁ 0 / 2) * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j) :=
  by exact NYMomentum.Provider.stable_of_decomposition W D n x

end NYMomentum

end
