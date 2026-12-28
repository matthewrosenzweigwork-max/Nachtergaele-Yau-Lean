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
public import NYMomentum.Defs.DensityMatrixGaussian
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Defs.Space
public import NYMomentum.Provider.TruncatedLeGaussian

/-!
# `truncated_le_gaussian`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 418-419.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 1.3 (l. 418-419). The Gaussian sum over `|p| ≤ K` is at most the full sum of (1.8). -/
theorem truncated_le_gaussian (Γ : DensityMatrix d L) (c K : ℝ) :
    ∫⁻ p in {p : Space d | ‖p‖ ≤ K}, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂Γ.momentumMeasure ≤
      Γ.gaussian c :=
  by exact NYMomentum.Provider.truncated_le_gaussian Γ c K

end NYMomentum

end
