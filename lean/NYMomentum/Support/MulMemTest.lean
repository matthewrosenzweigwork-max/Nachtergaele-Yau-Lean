module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.IsAnalytic
public import NYMomentum.Defs.Test
public import NYMomentum.Lib.D.MulTest

/-!
# `mul_mem_test`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Used in `l_pair`: an analytic function times a smooth one is smooth. -/
theorem mul_mem_test {D φ : Config d L n → ℂ} (hD : IsAnalytic D) (h : φ ∈ Test d L n) :
    D * φ ∈ Test d L n := by
  exact NYMomentum.D.mul_mem_test_of_analytic hD h

end NYMomentum

end
