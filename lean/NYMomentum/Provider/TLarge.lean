module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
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
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.LimitsBlowUp
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.TightDense
public import NYMomentum.Lib.F.Large

/-!
# Proof of `t_large`

The proof of `t_large`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)]

/-- Proof of `NYMomentum.t_large`: Theorem 5.1 (l. 1367-1384). -/
theorem t_large (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (hL : Tendsto Ls atTop atTop)
    (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ) (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j)
    (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) :
    LimitsBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) ∧
    CutBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) ∧
    ∀ (φ : ℕ → ℕ) (ν : Measure (Space d)), StrictMono φ → IsFiniteMeasure ν →
      (∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ (φ j)).averagedMeasure W (t₀ (φ j)) (τ (φ j)))
        atTop (𝓝 (∫ p, f p ∂ν))) →
      ∀ a > 0, ∫⁻ p, ENNReal.ofReal (Real.exp (a * ‖p‖)) ∂ν = ∞ :=
  F.t_large_of_limitsBlowUp Ls W Γ t₀ τ h (F.limitsBlowUp_averaged hd W hW hL Γ t₀ τ hτ h)

end NYMomentum.Provider

end
