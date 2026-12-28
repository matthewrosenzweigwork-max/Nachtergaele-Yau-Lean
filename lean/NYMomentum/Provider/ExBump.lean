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
public import NYMomentum.Lib.I.Bump

/-!
# Proof of `ex_bump`

The proof of `ex_bump`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)]

/-- Proof of `NYMomentum.ex_bump`: Example 7.2 (l. 2656-2674). -/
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
  by
  have _ := hm
  have _ := hξ
  have hζ := I.continuous_of_lift hs.continuous
  have hM (j : ℕ) (a : ℝ) (ha : a > 0) : (Γ j).M a = ∞ :=
    I.M_eq_top_of_bump hd hβ m hζ h0 hU (Γ j) (hΓ j) ha
  refine ⟨⟨_, _, ?_, fun K hK => I.tendsto_lintegral_momentumMeasure Ls hd hL hβ m Γ hΓ hK hc,
    ENNReal.Tendsto.const_mul (I.tendsto_lintegral_ball _) (.inr ENNReal.ofReal_ne_top)⟩, hM,
    fun j => ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (I.lintegral_freeDens_lt_top m hc')
  · by_contra h
    exact (I.M_lt_top_of_gaussian (Γ j) (a := 1) hc (lt_top_iff_ne_top.2 h)).ne (hM j 1 one_pos)

end NYMomentum.Provider

end
