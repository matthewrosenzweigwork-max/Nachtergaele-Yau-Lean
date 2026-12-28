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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixGaussian
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Defs.Space

/-!
# Proof of `truncated_le_gaussian`

The proof of `truncated_le_gaussian`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.truncated_le_gaussian`: Section 1.3 (l. 418-419). -/
theorem truncated_le_gaussian (Γ : DensityMatrix d L) (c K : ℝ) :
    ∫⁻ p in {p : Space d | ‖p‖ ≤ K}, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂Γ.momentumMeasure ≤
      Γ.gaussian c := by
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  have hf : Measurable fun p : Space d => ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) :=
    (by fun_prop : Continuous fun p : Space d => Real.exp (c * ‖p‖ ^ 2)).measurable.ennreal_ofReal
  unfold DensityMatrix.momentumMeasure DensityMatrix.gaussian
  rw [lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
  refine congrArg _ (tsum_congr fun k => ?_)
  rw [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

end NYMomentum.Provider

end
