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
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixM
public import NYMomentum.Defs.FreeInteraction
public import NYMomentum.Defs.IsLocalGibbs
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.MultipliersScale
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Provider.PFreeRigid

/-!
# `p_free_rigid`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2509-2513.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- Proposition 7.1(ii) (l. 2509-2512). If the free gas has a finite exponential moment at fixed
`L`, then each multiplier that is constant on an open set is constant. -/
theorem p_free_rigid {L : ℝ} [Fact (0 < L)] (hd : 1 ≤ d) {βs : ℝ} (hβ : 0 < βs)
    (m : Multipliers d 1 βs) (Γ : DensityMatrix d L)
    (hΓ : IsLocalGibbs hβ (freeInteraction d) (m.scale L) Γ) {a t : ℝ} (ha : 0 < a)
    (hM : (Γ.evolve (freeInteraction d) t).M a < ∞) {U : Set (Torus d 1)} (hU : IsOpen U)
    (hne : U.Nonempty) :
    (∀ z, (∀ᵐ x ∂volume.restrict U, m.ζ x = z) → ∀ᵐ x, m.ζ x = z) ∧
    (∀ z, (∀ᵐ x ∂volume.restrict U, m.ξ x = z) → ∀ᵐ x, m.ξ x = z) ∧
    (∀ z, (∀ᵐ x ∂volume.restrict U, m.β x = z) → ∀ᵐ x, m.β x = z) :=
  by exact NYMomentum.Provider.p_free_rigid hd hβ m Γ hΓ ha hM hU hne

end NYMomentum

end
