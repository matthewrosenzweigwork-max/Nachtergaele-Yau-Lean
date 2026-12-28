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
public import NYMomentum.Defs.AssumptionI
public import NYMomentum.Defs.Decomposition
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Standing
public import NYMomentum.Provider.AssumptionIStanding

/-!
# `assumptionI_standing`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 250-256.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Section 1.1 (l. 250-256). Assumption I of Nachtergaele and Yau and `L > 2R` imply the standing
assumption (1.5): `W(0) ≥ W₀(0) > 0`. -/
theorem assumptionI_standing (W : Interaction 3 R) (hI : AssumptionI W) (hL : 2 * R < L) :
    (∀ D : Decomposition W, D.W₀ 0 ≤ W.toFun 0) ∧ 0 < W.toFun 0 ∧ Standing W L :=
  by exact NYMomentum.Provider.assumptionI_standing W hI hL

end NYMomentum

end
