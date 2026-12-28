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
public import NYMomentum.Provider.TLarge

/-!
# `t_large`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 1367-1384.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- Theorem 5.1 (l. 1367-1384). If the measures (5.1) are tight with masses bounded above and below,
and the time intervals do not shrink to zero, then every weak limit has the tail (5.3) and no
exponential moment, and the truncated moments (5.4) diverge. -/
theorem t_large (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (hL : Tendsto Ls atTop atTop)
    (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ) (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j)
    (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) :
    LimitsBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) ∧
    CutBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) ∧
    ∀ (φ : ℕ → ℕ) (ν : Measure (Space d)), StrictMono φ → IsFiniteMeasure ν →
      (∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ (φ j)).averagedMeasure W (t₀ (φ j)) (τ (φ j)))
        atTop (𝓝 (∫ p, f p ∂ν))) →
      ∀ a > 0, ∫⁻ p, ENNReal.ofReal (Real.exp (a * ‖p‖)) ∂ν = ∞ :=
  by exact NYMomentum.Provider.t_large hd W hW hL Γ t₀ τ hτ h

end NYMomentum

end
