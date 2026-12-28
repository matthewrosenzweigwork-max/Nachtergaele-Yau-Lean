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
public import NYMomentum.Lib.J.Scattering

/-!
# Proof of `scattering_tail`

The proof of `scattering_tail`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.scattering_tail`: Section 1.4, after (1.21) (l. 538-549). -/
theorem scattering_tail (f : Lp ℂ 2 (volume : Measure (Space 3))) (hf : f ≠ 0) {ρ : ℝ}
    (hs : ∀ᵐ x : Space 3, ρ < ‖x‖ → f x = 0) (ν : Space 3 → ℝ) {A P : ℝ}
    (hA : 0 < A)
    (h : ∀ p, P < ‖p‖ → ν p = A * ‖p‖⁻¹ ^ 4 * ‖∫ x, Complex.exp (-Complex.I * (⟪p, x⟫_ℝ : ℝ)) * f x‖ ^ 2)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ p in {p : Space 3 | P < ‖p‖}, ENNReal.ofReal (Real.exp (a * ‖p‖) * ν p) = ∞ :=
  NYMomentum.J.scattering_tail f hf hs ν hA h ha

end NYMomentum.Provider

end
