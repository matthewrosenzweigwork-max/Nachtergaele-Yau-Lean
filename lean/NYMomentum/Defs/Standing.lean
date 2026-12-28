module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Space

/-!
# `Standing`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- The standing assumption (1.5) that is not part of `Interaction`: `d ≥ 1`, `W ≢ 0`, `L > 2R`. -/
structure Standing (W : Interaction d R) (L : ℝ) : Prop where
  dim : 1 ≤ d
  ne_zero : W.toFun ≠ 0
  range : 2 * R < L

end NYMomentum

end
