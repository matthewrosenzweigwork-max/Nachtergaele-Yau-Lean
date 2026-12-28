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
public import NYMomentum.Provider.RSparseExample

/-!
# `r_sparse_example`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 366-379.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- Remark 1.4, example (l. 366-379). The measure `∑_j e^{-r_j²} δ_{r_{j+1}}` has no exponential
moment, yet its tail beyond `r_j` is at most `2e^{-r_j²}`, which also beats the factor (1.12) along
`M = r_j`. -/
theorem r_sparse_example :
    (∀ a > 0, ∫⁻ r, ENNReal.ofReal (Real.exp (a * r)) ∂sparseMeasure =
        ∑' j, ENNReal.ofReal (Real.exp (a * sparseR j ^ 3 - sparseR j ^ 2)) ∧
      ∫⁻ r, ENNReal.ofReal (Real.exp (a * r)) ∂sparseMeasure = ∞) ∧
    (∀ j, sparseMeasure (Set.Ioi (sparseR j)) =
      ∑' k, ENNReal.ofReal (Real.exp (-sparseR (j + k) ^ 2))) ∧
    (∀ j, sparseMeasure (Set.Ioi (sparseR j)) ≤ ENNReal.ofReal (2 * Real.exp (-sparseR j ^ 2))) ∧
    ∀ T₀ δ : ℝ, 0 < T₀ → 0 < δ → Tendsto (fun j => ENNReal.ofReal
      (δ⁻¹ * T₀ * sparseR j * Real.exp (δ⁻¹ * T₀ * sparseR j)) * sparseMeasure (Set.Ioi (sparseR j)))
      atTop (𝓝 0) :=
  by exact NYMomentum.Provider.r_sparse_example

end NYMomentum

end
