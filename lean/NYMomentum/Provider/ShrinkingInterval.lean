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
public import NYMomentum.Defs.CutBlowUp
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixAveragedMeasure
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.LimitsBlowUp
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.TightDense
public import NYMomentum.Lib.M.Shrink

/-!
# Proof of `shrinking_interval`

The proof of `shrinking_interval`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)]

/-- Proof of `NYMomentum.shrinking_interval`: Section 5 (l. 1393-1415). -/
theorem shrinking_interval (hd : 1 ≤ d) (W : Interaction d R) (hL : Tendsto Ls atTop atTop) {k : ℝ}
    (hk : 0 < k) :
    ∃ (Γ : ∀ j, DensityMatrix d (Ls j)) (τ : ℕ → ℝ),
      (∀ j q, (Γ j).N q = if ‖momentum (Ls j) q‖ ≤ k then 1 else 0) ∧
      (∀ j, 0 < τ j ∧ τ j ≤ (Ls j)⁻¹) ∧
      TightDense (fun j => (Γ j).averagedMeasure W 0 (τ j)) ∧
      (∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ j).averagedMeasure W 0 (τ j)) atTop
        (𝓝 (((2 * Real.pi) ^ d)⁻¹ * ∫ p in {p : Space d | ‖p‖ ≤ k}, f p))) ∧
      ¬ LimitsBlowUp (fun j => (Γ j).averagedMeasure W 0 (τ j)) ∧
      (∀ a > 0, limsup (fun j => ∫⁻ p in {p | ‖p‖ ≤ √(Real.log (Ls j))},
        ENNReal.ofReal (Real.exp (a * ‖p‖)) ∂(Γ j).averagedMeasure W 0 (τ j)) atTop < ∞) ∧
      ¬ CutBlowUp (fun j => (Γ j).averagedMeasure W 0 (τ j)) :=
  M.shrinking_interval W hL hk

end NYMomentum.Provider

end
