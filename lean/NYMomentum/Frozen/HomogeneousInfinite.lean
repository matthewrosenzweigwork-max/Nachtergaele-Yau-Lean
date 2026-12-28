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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixM
public import NYMomentum.Defs.HomK
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsGrandCanonical
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Standing
public import NYMomentum.Support.IsSelfAdjointHomK
public import NYMomentum.Provider.HomogeneousInfinite

/-!
# `homogeneous_infinite`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 681-698.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- Section 2 (l. 681-698). A homogeneous grand-canonical Gibbs state, also with a constant momentum
multiplier `α`, has `M_a(Γ) = ∞` for every `a > 0`. -/
theorem homogeneous_infinite {L : ℝ} [Fact (0 < L)] (W : Interaction d R) (hW : Standing W L)
    {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) (Γ : DensityMatrix d L)
    (hΓ : IsGrandCanonical (homK W L β μ α) (isSelfAdjoint_homK W L hβ μ α) Γ) {a : ℝ}
    (ha : 0 < a) : Γ.M a = ∞ :=
  by exact NYMomentum.Provider.homogeneous_infinite W hW hβ μ α Γ hΓ ha

end NYMomentum

end
