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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixAveragedMeasure
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IteratedBlowUp
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.TightDense
public import NYMomentum.Provider.CIteratedLarge

/-!
# `c_iterated_large`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2459-2470.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- Corollary 6.4, measures of Theorem 5.1 (l. 2459-2470). For the measures of Theorem 5.1, the
truncated moments (6.41) diverge if the volume limit is taken before `K → ∞`. -/
theorem c_iterated_large (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0)
    (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ)
    (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j)
    (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) :
    IteratedBlowUp fun j => (Γ j).averagedMeasure W (t₀ j) (τ j) :=
  by exact NYMomentum.Provider.c_iterated_large hd W hW hL Γ t₀ τ hτ h

end NYMomentum

end
