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
public import NYMomentum.Defs.DensityMatrixAveragedMeasure
public import NYMomentum.Defs.DensityMatrixDensity
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Space
public import NYMomentum.Lib.L.Average

/-!
# Proof of `averagedMeasure_mass`

The proof of `averagedMeasure_mass`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.averagedMeasure_mass`: Section 5, after (5.1) (l. 1362-1364). -/
theorem averagedMeasure_mass (Γ : DensityMatrix d L) (W : Interaction d R) (t₀ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : (Γ.averagedMeasure W t₀ τ) Set.univ = Γ.density :=
  NYMomentum.L.averagedMeasure_univ Γ W t₀ hτ

end NYMomentum.Provider

end
