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
public import NYMomentum.Defs.Coeff
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.IsAnalytic
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.D.Analytic

/-!
# Proof of `l_analytic`

The proof of `l_analytic`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.l_analytic`: Lemma 2.1 (l. 662-665). -/
theorem l_analytic (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (ψ : sector d L n)
    (h : ∑' K, ENNReal.ofReal ((∑ j, Real.exp (a * ‖momentum L (K j)‖)) *
      ‖coeff (ψ : L2 d L n) K‖ ^ 2) < ∞) :
    ∃ f : Config d L n → ℂ, IsAnalytic f ∧ ((ψ : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] f :=
  by
  refine NYMomentum.D.exists_isAnalytic_of_weighted hn ha (ψ : L2 d L n) ?_
  have h1 := ENNReal.summable_toReal h.ne
  refine h1.congr fun K => ENNReal.toReal_ofReal ?_
  exact mul_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (sq_nonneg _)

end NYMomentum.Provider

end
