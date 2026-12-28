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
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Defs.HomK
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.InteractionStable
public import NYMomentum.Defs.IsCanonical
public import NYMomentum.Defs.LimitsBlowUp
public import NYMomentum.Defs.Space
public import NYMomentum.Support.IsSelfAdjointHomK
public import NYMomentum.Provider.CGibbsCanonical

/-!
# `c_gibbs_canonical`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 1946-1963.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- Corollary 6.1, canonical (l. 1946-1963). The same for canonical Gibbs states with density
tending to a positive limit. -/
theorem c_gibbs_canonical (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (hS : W.Stable)
    (hL : Tendsto Ls atTop atTop) (hR : ∀ j, 2 * R < Ls j) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    (α : Space d) (N : ℕ → ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hN : Tendsto (fun j => (N j : ℝ) / Ls j ^ d) atTop (𝓝 ρ)) :
    (∀ j, ∃ Γ, IsCanonical (homK W (Ls j) β μ α) (isSelfAdjoint_homK W _ hβ μ α) (N j) Γ) ∧
    ∀ Γ : ∀ j, DensityMatrix d (Ls j),
      (∀ j, IsCanonical (homK W (Ls j) β μ α) (isSelfAdjoint_homK W _ hβ μ α) (N j) (Γ j)) →
      LimitsBlowUp (fun j => (Γ j).momentumMeasure) ∧ CutBlowUp (fun j => (Γ j).momentumMeasure) :=
  by exact NYMomentum.Provider.c_gibbs_canonical hd W hW hS hL hR hβ μ α N hρ hN

end NYMomentum

end
