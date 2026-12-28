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
public import NYMomentum.Defs.SparseMeasure
public import NYMomentum.Defs.SparseR
public import NYMomentum.Lib.J.Sparse

/-!
# Proof of `r_sparse_example`

The proof of `r_sparse_example`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.r_sparse_example`: Remark 1.4, example (l. 366-379). -/
theorem r_sparse_example :
    (∀ a > 0, ∫⁻ r, ENNReal.ofReal (Real.exp (a * r)) ∂sparseMeasure =
        ∑' j, ENNReal.ofReal (Real.exp (a * sparseR j ^ 3 - sparseR j ^ 2)) ∧
      ∫⁻ r, ENNReal.ofReal (Real.exp (a * r)) ∂sparseMeasure = ∞) ∧
    (∀ j, sparseMeasure (Set.Ioi (sparseR j)) =
      ∑' k, ENNReal.ofReal (Real.exp (-sparseR (j + k) ^ 2))) ∧
    (∀ j, sparseMeasure (Set.Ioi (sparseR j)) ≤ ENNReal.ofReal (2 * Real.exp (-sparseR j ^ 2))) ∧
    ∀ T₀ δ : ℝ, 0 < T₀ → 0 < δ → Tendsto (fun j => ENNReal.ofReal
      (δ⁻¹ * T₀ * sparseR j * Real.exp (δ⁻¹ * T₀ * sparseR j)) * sparseMeasure (Set.Ioi (sparseR j)))
      atTop (𝓝 0) := by
  refine ⟨fun a ha => ⟨NYMomentum.J.lintegral_exp_sparseMeasure a, ?_⟩,
    NYMomentum.J.sparseMeasure_Ioi, NYMomentum.J.sparseMeasure_Ioi_le,
    fun T₀ δ hT hδ => NYMomentum.J.tendsto_mul_sparseMeasure_Ioi (mul_pos (inv_pos.2 hδ) hT)⟩
  rw [NYMomentum.J.lintegral_exp_sparseMeasure]
  exact NYMomentum.J.tsum_exp_sparse_eq_top ha

end NYMomentum.Provider

end
