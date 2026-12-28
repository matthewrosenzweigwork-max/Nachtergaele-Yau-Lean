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
public import NYMomentum.Defs.IsGrandCanonical
public import NYMomentum.Defs.LimitsBlowUp
public import NYMomentum.Defs.Space
public import NYMomentum.Support.IsSelfAdjointHomK
public import NYMomentum.Lib.L.Gibbs

/-!
# Proof of `c_gibbs_grand`

The proof of `c_gibbs_grand`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)]

/-- Proof of `NYMomentum.c_gibbs_grand`: Corollary 6.1, grand-canonical (l. 1946-1963). -/
theorem c_gibbs_grand (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (hS : W.Stable)
    (hL : Tendsto Ls atTop atTop) (hR : ∀ j, 2 * R < Ls j) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    (α : Space d) :
    (∀ j, ∃ Γ, IsGrandCanonical (homK W (Ls j) β μ α) (isSelfAdjoint_homK W _ hβ μ α) Γ) ∧
    ∀ Γ : ∀ j, DensityMatrix d (Ls j),
      (∀ j, IsGrandCanonical (homK W (Ls j) β μ α) (isSelfAdjoint_homK W _ hβ μ α) (Γ j)) →
      LimitsBlowUp (fun j => (Γ j).momentumMeasure) ∧ CutBlowUp (fun j => (Γ j).momentumMeasure) :=
  NYMomentum.L.gibbs_grand Ls hd W hW hS hL hR hβ μ α

end NYMomentum.Provider

end
