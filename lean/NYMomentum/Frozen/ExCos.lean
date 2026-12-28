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
public import NYMomentum.Provider.ExCos

/-!
# `ex_cos`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2703-2732.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- Example 7.4, the recurrence (l. 2703-2732). Nonzero square summable solutions of the recurrence
satisfy `A^{-j}/(j!)² ≤ |c_j| ≤ A^j/(j!)²` for large `j`; all their exponential moments are finite
and all Gaussian ones infinite. -/
theorem ex_cos {L v E : ℝ} (hL : 0 < L) (hv : v ≠ 0) (c : ℕ → ℂ) (h0 : c 0 = 0) (hc : c ≠ 0)
    (hs : Summable fun j => ‖c j‖ ^ 2)
    (hrec : ∀ j : ℕ, 1 ≤ j → (((2 * Real.pi / L) ^ 2 * (j : ℝ) ^ 2 - E : ℝ) : ℂ) * c j =
      -(v / 2 : ℝ) * (c (j - 1) + c (j + 1))) :
    (∃ A > 1, ∀ᶠ j : ℕ in atTop, A⁻¹ ^ j / (j.factorial : ℝ) ^ 2 ≤ ‖c j‖ ∧
      ‖c j‖ ≤ A ^ j / (j.factorial : ℝ) ^ 2) ∧
    (∀ a > 0, Summable fun j : ℕ => Real.exp (a * j) * ‖c j‖ ^ 2) ∧
    (∀ b > 0, ¬ Summable fun j : ℕ => Real.exp (b * j ^ 2) * ‖c j‖ ^ 2) :=
  by exact NYMomentum.Provider.ex_cos hL hv c h0 hc hs hrec

end NYMomentum

end
