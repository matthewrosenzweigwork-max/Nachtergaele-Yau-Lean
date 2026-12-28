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
public import NYMomentum.Provider.NoExponentialSubsequence

/-!
# `no_exponential_subsequence`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2765-2766.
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

/-- Section 7.3 (l. 2765-2766). No `C, b > 0` and `M_i → ∞` satisfy `limsup_L ν_L(|p| > M_i) ≤ C
e^{-bM_i}` for all `i`; also along subsequences in `L`. -/
theorem no_exponential_subsequence (s : ℕ → ℕ) (hs : StrictMono s) :
    ¬ ∃ (C b : ℝ) (M : ℕ → ℝ), 0 < C ∧ 0 < b ∧ Tendsto M atTop atTop ∧
      ∀ i, limsup (fun j => (Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j)) {p | M i < ‖p‖}) atTop ≤
        ENNReal.ofReal (C * Real.exp (-b * M i)) :=
  by exact NYMomentum.Provider.no_exponential_subsequence s hs

end NYMomentum

end
