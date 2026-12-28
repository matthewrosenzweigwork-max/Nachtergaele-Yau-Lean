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
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.InteractionPeriodic
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Torus
public import NYMomentum.Provider.PotentialSymmetrized

/-!
# `potential_symmetrized`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 860-864.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 3.1 (l. 860-864). `½ ∑_{i≠j} β(xᵢ) W_L(xᵢ - xⱼ) = ∑_{i<j} ½(β(xᵢ) + β(xⱼ)) W_L(xᵢ -
xⱼ)`. -/
theorem potential_symmetrized {βs : ℝ} (W : Interaction d R) (m : Multipliers d L βs)
    (X : Config d L n) :
    (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, m.β (X i) * W.periodic L (X i - X j) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) :=
  by exact NYMomentum.Provider.potential_symmetrized W m X

end NYMomentum

end
