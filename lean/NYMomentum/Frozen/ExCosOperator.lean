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
public import NYMomentum.Defs.Coeff
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.ExpNormSq
public import NYMomentum.Defs.IsCosEigen
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.RelOdd
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Provider.ExCosOperator

/-!
# `ex_cos_operator`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2703-2732.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Example 7.4, the operator (l. 2703-2732). The operator with potential `v cos(2π(x₁ - x₂)/L)` on
odd functions has an orthonormal basis of eigenfunctions with eigenvalues tending to infinity; the
coefficients of every eigenfunction satisfy the recurrence, and its exponential moments are finite,
its Gaussian ones infinite. -/
theorem ex_cos_operator {v : ℝ} (hv : v ≠ 0) :
    (∃ (b : ℕ → sector 1 L 2) (E : ℕ → ℝ), Orthonormal ℂ b ∧
      (Submodule.span ℂ (Set.range b)).topologicalClosure = relOdd L ∧ Tendsto E atTop atTop ∧
      ∀ j, IsCosEigen v (E j) (b j : L2 1 L 2)) ∧
    ∀ (ψ : relOdd L) (E : ℝ), ψ ≠ 0 → IsCosEigen v E ((ψ : sector 1 L 2) : L2 1 L 2) →
      (∀ c : ℕ → ℂ, (∀ j : ℕ, c j = coeff ((ψ : sector 1 L 2) : L2 1 L 2)
            (fun i _ => if i = 0 then (j : ℤ) else -(j : ℤ))) →
        c 0 = 0 ∧ c ≠ 0 ∧ (Summable fun j => ‖c j‖ ^ 2) ∧
        ∀ j : ℕ, 1 ≤ j → (((2 * Real.pi / L) ^ 2 * (j : ℝ) ^ 2 - E : ℝ) : ℂ) * c j =
          -(v / 2 : ℝ) * (c (j - 1) + c (j + 1))) ∧
      (∀ a > 0, expNormSq a ((ψ : sector 1 L 2) : L2 1 L 2) < ∞) ∧
      ∀ b > 0, ∑' K : Fin 2 → Mode 1, ENNReal.ofReal ((∑ j, Real.exp (b * ‖momentum L (K j)‖ ^ 2)) *
        ‖coeff ((ψ : sector 1 L 2) : L2 1 L 2) K‖ ^ 2) = ∞ :=
  by exact NYMomentum.Provider.ex_cos_operator hv

end NYMomentum

end
