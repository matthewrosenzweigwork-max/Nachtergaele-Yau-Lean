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
public import NYMomentum.Provider.DecomposableNegative

/-!
# `decomposable_negative`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2383-2389.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- Section 6.2, discontinuous inverse temperature (l. 2383-2389). Interactions with the
decomposition (6.15) can take negative values. -/
theorem decomposable_negative (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∃ W : Interaction d R, Nonempty (Decomposition W) ∧ ∃ x, W.toFun x < 0 :=
  by exact NYMomentum.Provider.decomposable_negative hd hR

end NYMomentum

end
