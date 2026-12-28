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
public import NYMomentum.Lib.J.Recurrence

/-!
# Proof of `ex_cos`

The proof of `ex_cos`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- Proof of `NYMomentum.ex_cos`: Example 7.4, the recurrence (l. 2703-2732). -/
theorem ex_cos {L v E : ℝ} (hL : 0 < L) (hv : v ≠ 0) (c : ℕ → ℂ) (h0 : c 0 = 0) (hc : c ≠ 0)
    (hs : Summable fun j => ‖c j‖ ^ 2)
    (hrec : ∀ j : ℕ, 1 ≤ j → (((2 * Real.pi / L) ^ 2 * (j : ℝ) ^ 2 - E : ℝ) : ℂ) * c j =
      -(v / 2 : ℝ) * (c (j - 1) + c (j + 1))) :
    (∃ A > 1, ∀ᶠ j : ℕ in atTop, A⁻¹ ^ j / (j.factorial : ℝ) ^ 2 ≤ ‖c j‖ ∧
      ‖c j‖ ≤ A ^ j / (j.factorial : ℝ) ^ 2) ∧
    (∀ a > 0, Summable fun j : ℕ => Real.exp (a * j) * ‖c j‖ ^ 2) ∧
    (∀ b > 0, ¬ Summable fun j : ℕ => Real.exp (b * j ^ 2) * ‖c j‖ ^ 2) :=
  have _ := h0
  NYMomentum.J.ex_cos hL hv c hc hs hrec

end NYMomentum.Provider

end
