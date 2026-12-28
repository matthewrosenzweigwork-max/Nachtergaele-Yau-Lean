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
public import NYMomentum.Provider.CutoffWeight

/-!
# `cutoff_weight`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2771-2783.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0)
  (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ)
  (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j)
  (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j))
include hd hW hL hτ h

/-- Section 7.3 (l. 2771-2783). For functions with `|φ̂_M(p)| ≤ e^{-M²}` for `|p| ≥ 2M`, `e^{bM}`
times either error integral against a weak limit tends to infinity. -/
theorem cutoff_weight (s : ℕ → ℕ) (hs : StrictMono s) (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (hw : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p
      ∂(Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j))) atTop (𝓝 (∫ p, f p ∂ν)))
    (φ : ℝ → Space d → ℂ) (hφ : ∀ M p, 2 * M ≤ ‖p‖ → ‖φ M p‖ ≤ Real.exp (-M ^ 2)) (j : ℕ) {b : ℝ}
    (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (‖1 - φ M p‖ * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) ∧
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (|1 - ‖φ M p‖ ^ 2| * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) :=
  by exact NYMomentum.Provider.cutoff_weight s hs ν hw φ hφ j hb

end NYMomentum

end
