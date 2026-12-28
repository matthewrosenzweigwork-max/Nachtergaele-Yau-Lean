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

/-!
# Proof of `averaged_derivative`

The proof of `averaged_derivative`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.averaged_derivative`: Section 5 (l. 1389-1391). -/
theorem averaged_derivative (f f' : ℕ → ℝ → ℂ) (t₀ τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (hf : ∀ j t, HasDerivAt (f j) (f' j t) t) (hf' : ∀ j, Continuous (f' j)) {C : ℝ}
    (hC : ∀ j t, ‖f j t‖ ≤ C) :
    Tendsto (fun j => ((τ j)⁻¹ : ℂ) * ∫ t in (t₀ j)..(t₀ j + τ j), f' j t) atTop (𝓝 0) := by
  have h : ∀ j, ∫ t in (t₀ j)..(t₀ j + τ j), f' j t = f j (t₀ j + τ j) - f j (t₀ j) := fun j =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf j t)
      ((hf' j).intervalIntegrable _ _)
  refine squeeze_zero_norm' (a := fun j => (τ j)⁻¹ * (C + C)) ?_ ?_
  · filter_upwards [hτ.eventually_gt_atTop 0] with j hj
    rw [h, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hj.le]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (hC _ _) (hC _ _))
  · simpa using hτ.inv_tendsto_atTop.mul_const (C + C)

end NYMomentum.Provider

end
