module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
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
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.Space

/-!
# `DensityMatrix.averagedMeasure`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)]

/-- The time-averaged momentum measure (5.1) per unit volume, over the interval `[t₀, t₀ + τ]`. -/
def DensityMatrix.averagedMeasure (Γ : DensityMatrix d L) (W : Interaction d R) (t₀ τ : ℝ) :
    Measure (Space d) :=
  ENNReal.ofReal ((τ * L ^ d)⁻¹) • Measure.sum fun k : Mode d =>
    (∫⁻ t in Set.Icc t₀ (t₀ + τ), ENNReal.ofReal ((Γ.evolve W t).N k)) •
      Measure.dirac (momentum L k)

end NYMomentum

end
