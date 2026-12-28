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
public import NYMomentum.Provider.AveragedMeasureMass

/-!
# `averagedMeasure_mass`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 1362-1364.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 5, after (5.1) (l. 1362-1364). The mass of the averaged measure (5.1) is the particle
number per unit volume at time zero. -/
theorem averagedMeasure_mass (Γ : DensityMatrix d L) (W : Interaction d R) (t₀ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : (Γ.averagedMeasure W t₀ τ) Set.univ = Γ.density :=
  by exact NYMomentum.Provider.averagedMeasure_mass Γ W t₀ hτ

end NYMomentum

end
