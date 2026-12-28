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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsLocalGibbs
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Space
public import NYMomentum.Provider.ExistsLocalGibbsOfNonneg

/-!
# `exists_localGibbs_of_nonneg`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 892-893.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Section 3.1 (l. 892-893). For `W ≥ 0` the grand-canonical local Gibbs state exists. -/
theorem exists_localGibbs_of_nonneg {βs : ℝ} (hd : 1 ≤ d) (hβ : 0 < βs) (W : Interaction d R)
    (h0 : ∀ x, 0 ≤ W.toFun x) (m : Multipliers d L βs) : ∃ Γ, IsLocalGibbs hβ W m Γ :=
  by exact NYMomentum.Provider.exists_localGibbs_of_nonneg hd hβ W h0 m

end NYMomentum

end
