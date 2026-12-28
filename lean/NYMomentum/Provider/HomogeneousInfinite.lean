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
public import NYMomentum.Lib.G.Gibbs

/-!
# Proof of `homogeneous_infinite`

The proof of `homogeneous_infinite`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.homogeneous_infinite`: Section 2 (l. 681-698). -/
theorem homogeneous_infinite {L : ℝ} [Fact (0 < L)] (W : Interaction d R) (hW : Standing W L)
    {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) (Γ : DensityMatrix d L)
    (hΓ : IsGrandCanonical (homK W L β μ α) (isSelfAdjoint_homK W L hβ μ α) Γ) {a : ℝ}
    (ha : 0 < a) : Γ.M a = ∞ :=
  G.homogeneous_M_eq_top W hW hβ μ α Γ hΓ ha

end NYMomentum.Provider

end
