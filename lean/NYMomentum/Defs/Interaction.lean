module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Space

/-!
# `Interaction`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- A pair interaction: real, continuous, even, supported in the closed ball of radius `R`. That `W
≢ 0` and `L > 2R` is assumed separately, see `Standing`; `W = 0` is allowed here. -/
structure Interaction (d : ℕ) (R : ℝ) where
  toFun : Space d → ℝ
  continuous' : Continuous toFun
  even' : ∀ x, toFun (-x) = toFun x
  support' : tsupport toFun ⊆ Metric.closedBall 0 R

end NYMomentum

end
