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
public import NYMomentum.Defs.Space
public import NYMomentum.Provider.ScatteringTail

/-!
# `scattering_tail`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 538-549.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- Section 1.4, after (1.21) (l. 538-549). If `n(p) = A|p|^{-4}|f̂(p)|²` for `|p| > P` with `A > 0`
and `f ≠ 0` in `L²` of bounded support, then `n` has no exponential moment. -/
theorem scattering_tail (f : Lp ℂ 2 (volume : Measure (Space 3))) (hf : f ≠ 0) {ρ : ℝ}
    (hs : ∀ᵐ x : Space 3, ρ < ‖x‖ → f x = 0) (ν : Space 3 → ℝ) {A P : ℝ}
    (hA : 0 < A)
    (h : ∀ p, P < ‖p‖ → ν p = A * ‖p‖⁻¹ ^ 4 * ‖∫ x, Complex.exp (-Complex.I * (⟪p, x⟫_ℝ : ℝ)) * f x‖ ^ 2)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ p in {p : Space 3 | P < ‖p‖}, ENNReal.ofReal (Real.exp (a * ‖p‖) * ν p) = ∞ :=
  by exact NYMomentum.Provider.scattering_tail f hf hs ν hA h ha

end NYMomentum

end
