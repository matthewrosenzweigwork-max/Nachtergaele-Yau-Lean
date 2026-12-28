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
public import NYMomentum.Provider.LAnalytic

/-!
# `l_analytic`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 662-665.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Lemma 2.1 (l. 662-665). If `‖ψ‖_{a,n} < ∞`, then `ψ` has a jointly real analytic representative.
-/
theorem l_analytic (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (ψ : sector d L n)
    (h : ∑' K, ENNReal.ofReal ((∑ j, Real.exp (a * ‖momentum L (K j)‖)) *
      ‖coeff (ψ : L2 d L n) K‖ ^ 2) < ∞) :
    ∃ f : Config d L n → ℂ, IsAnalytic f ∧ ((ψ : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] f :=
  by exact NYMomentum.Provider.l_analytic hn ha ψ h

end NYMomentum

end
