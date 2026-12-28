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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixGaussian
public import NYMomentum.Defs.DensityMatrixM
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Defs.FreeInteraction
public import NYMomentum.Defs.IsLocalGibbs
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.MultipliersScale
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Provider.ExBump

/-!
# `ex_bump`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2656-2674.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- Example 7.2 (l. 2656-2674). The two limits do not commute: for constant `β₀`, `ξ₀ = 0` and a
smooth `ζ₀ ≠ 0` that vanishes on an open set, the limit `L → ∞` first gives a finite value, while at
fixed `L` every exponential and every Gaussian moment is infinite. -/
theorem ex_bump (hd : 1 ≤ d) (hL : Tendsto Ls atTop atTop) {βs : ℝ} (hβ : 0 < βs)
    (m : Multipliers d 1 βs) (hm : ∀ x, m.β x = βs) (hξ : m.ξ = 0)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin d → ℝ => m.ζ fun i => (x i : AddCircle (1 : ℝ)))
    (h0 : m.ζ ≠ 0) (hU : ∃ U : Set (Torus d 1), IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, m.ζ x = 0)
    (Γ : ∀ j, DensityMatrix d (Ls j))
    (hΓ : ∀ j, IsLocalGibbs hβ (freeInteraction d) (m.scale (Ls j)) (Γ j)) {c : ℝ} (hc : 0 < c)
    (hc' : c < βs / 2) :
    (∃ ℓ : ℝ → ℝ≥0∞, ∃ ℓ' < ∞, (∀ K > 0, Tendsto (fun j => ∫⁻ p in {p | ‖p‖ ≤ K},
        ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂(Γ j).momentumMeasure) atTop (𝓝 (ℓ K))) ∧
      Tendsto ℓ atTop (𝓝 ℓ')) ∧
    (∀ j, ∀ a > 0, (Γ j).M a = ∞) ∧ ∀ j, (Γ j).gaussian c = ∞ :=
  by exact NYMomentum.Provider.ex_bump hd hL hβ m hm hξ hs h0 hU Γ hΓ hc hc'

end NYMomentum

end
