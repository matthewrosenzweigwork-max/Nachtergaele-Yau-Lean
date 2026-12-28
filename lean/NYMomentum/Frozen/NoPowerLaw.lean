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
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Space
public import NYMomentum.Provider.NoPowerLaw

/-!
# `no_power_law`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 516-517.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 1.4 (l. 516-517). The Fourier transform of a smooth compactly supported potential has no
power law `|k|^{-l}` at infinity, not even as a lower bound. -/
theorem no_power_law (hd : 1 ≤ d) (W : Interaction d R)
    (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W.toFun) :
    ¬ ∃ A > 0, ∃ l : ℝ, ∀ᶠ k : Space d in Filter.cocompact (Space d), A ≤ ‖k‖ ^ l *
      ‖∫ x, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℝ)) * (W.toFun x : ℂ)‖ :=
  by exact NYMomentum.Provider.no_power_law hd W hW

end NYMomentum

end
