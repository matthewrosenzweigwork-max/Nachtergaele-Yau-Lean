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
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Defs.FreeInteraction
public import NYMomentum.Defs.IsLocalGibbs
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.MultipliersScale
public import NYMomentum.Defs.Space
public import NYMomentum.Lib.I.FreeLimit

/-!
# Proof of `p_free_introweak`

The proof of `p_free_introweak`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.p_free_introweak`: Proposition 7.1(i), "in particular" (l. 2508). -/
theorem p_free_introweak (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hd : 1 ≤ d)
    (hL : Tendsto Ls atTop atTop) {βs : ℝ} (hβ : 0 < βs) (m : Multipliers d 1 βs)
    (Γ : ∀ j, DensityMatrix d (Ls j))
    (hΓ : ∀ j, IsLocalGibbs hβ (freeInteraction d) (m.scale (Ls j)) (Γ j)) {c : ℝ} (hc : 0 < c)
    (hc' : c < βs / 2) :
    ∃ C : ℝ, ∀ T₀ > 0, ∀ K > 0, limsup (fun j => ⨆ t ∈ Set.Icc 0 (T₀ * Ls j), ∫⁻ p in {p | ‖p‖ ≤ K},
      ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂((Γ j).evolve (freeInteraction d) t).momentumMeasure)
        atTop ≤ ENNReal.ofReal C :=
  by
  have hfin := I.lintegral_freeDens_lt_top m hc'
  set T := ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
    ∫⁻ p : Space d, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2) * I.freeDens m p) with hT
  have hTfin : T < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  refine ⟨T.toReal, fun T₀ hT₀ K hK => ?_⟩
  rw [ENNReal.ofReal_toReal hTfin.ne]
  have h1 (j : ℕ) : (⨆ t ∈ Set.Icc 0 (T₀ * Ls j), ∫⁻ p in {p | ‖p‖ ≤ K},
      ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂((Γ j).evolve (freeInteraction d) t).momentumMeasure) =
      ∫⁻ p in {p | ‖p‖ ≤ K}, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂(Γ j).momentumMeasure := by
    have hLj : 0 < Ls j := Fact.out
    simp only [I.momentumMeasure_evolve_free]
    exact biSup_const ⟨0, le_rfl, by positivity⟩
  simp only [h1]
  rw [(I.tendsto_lintegral_momentumMeasure Ls hd hL hβ m Γ hΓ hK hc).limsup_eq]
  exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

end NYMomentum.Provider

end
