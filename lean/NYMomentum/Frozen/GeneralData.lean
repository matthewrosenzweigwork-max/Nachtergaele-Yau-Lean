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
public import NYMomentum.Defs.DensityMatrixDensity
public import NYMomentum.Defs.DensityMatrixExpect
public import NYMomentum.Defs.HomK
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.LimitsBlowUp
public import NYMomentum.Defs.Space
public import NYMomentum.Support.IsSelfAdjointHomK
public import NYMomentum.Provider.GeneralData

/-!
# `general_data`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2070-2076.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- Section 6.1 (l. 2070-2076). For a stable `W`, bounds `cV ≤ ⟨𝒩⟩₀ ≤ CV` and `⟨H⟩₀ ≤ CV` suffice
for Theorem 5.1. Here `homK W L 1 (-B) 0` is `H + B𝒩 ≥ 0`, and given the bound on `⟨𝒩⟩₀` the bound
on `⟨H + B𝒩⟩₀` is the one on `⟨H⟩₀`. -/
theorem general_data (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j))
    (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j)) {c C : ℝ} (hc : 0 < c)
    (hN : ∀ j, ENNReal.ofReal c ≤ (Γ j).density ∧ (Γ j).density ≤ ENNReal.ofReal C)
    (hH : ∀ j, (Γ j).expect (homK W (Ls j) 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) ≤
      ENNReal.ofReal (C * Ls j ^ d))
    (t₀ τ : ℕ → ℝ) (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j) :
    LimitsBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) ∧
      CutBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) :=
  by exact NYMomentum.Provider.general_data hd W hW hB hS hL Γ hc hN hH t₀ τ hτ

end NYMomentum

end
