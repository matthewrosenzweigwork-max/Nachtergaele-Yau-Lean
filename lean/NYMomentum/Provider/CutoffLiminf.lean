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
public import NYMomentum.Defs.DensityMatrixAveragedMeasure
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.TightDense
public import NYMomentum.Lib.F.Large

/-!
# Proof of `cutoff_liminf`

The proof of `cutoff_liminf`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)] {W : Interaction d R} {Γ : ∀ j, DensityMatrix d (Ls j)} {t₀ τ : ℕ → ℝ}

/-- Proof of `NYMomentum.cutoff_liminf`: Section 7.3 (l. 2756-2764). -/
theorem cutoff_liminf (s : ℕ → ℕ) (hs : StrictMono s) (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (hw : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p
      ∂(Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j))) atTop (𝓝 (∫ p, f p ∂ν)))
    (hd : 1 ≤ d := by assumption) (hW : W.toFun ≠ 0 := by assumption) (hL : Tendsto Ls atTop atTop := by assumption)
    (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j := by assumption)
    (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j) := by assumption) :
    ∀ b > 0, Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) *
      liminf (fun j => (Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j)) {p | M < ‖p‖}) atTop)
        atTop (𝓝 ∞) :=
  F.cutoff_liminf_of_limitsBlowUp Ls W Γ t₀ τ h (F.limitsBlowUp_averaged hd W hW hL Γ t₀ τ hτ h) s hs ν hw

end NYMomentum.Provider

end
