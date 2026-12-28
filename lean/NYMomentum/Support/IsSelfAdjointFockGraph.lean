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
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.FockGraph
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.SectorOps
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Lib.A.FockOperator

/-!
# `isSelfAdjoint_fockGraph`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- Used in `DensityMatrix.expect`: a direct sum of self-adjoint operators is self-adjoint. -/
theorem isSelfAdjoint_fockGraph {L : ℝ} [Fact (0 < L)] (A : SectorOps d L)
    (hA : ∀ n, IsSelfAdjoint (A n)) : IsSelfAdjoint (fockGraph A).toLinearPMap := by exact NYMomentum.A.isSelfAdjoint_fock A hA

end NYMomentum

end
