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
public import NYMomentum.Defs.Decomposition
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixAveragedMeasure
public import NYMomentum.Defs.DensityMatrixDensity
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixKineticDensity
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsLocalGibbs
public import NYMomentum.Defs.IteratedBlowUp
public import NYMomentum.Defs.LimitsBlowUp
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.MultipliersScale
public import NYMomentum.Defs.MultipliersVariation
public import NYMomentum.Defs.Space
public import NYMomentum.Lib.K.Final

/-!
# Proof of `weak`

The proof of `weak` (2077-2378, 2453-2479), from the results in `NYMomentum/Lib/K`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.weak`: Proposition 6.2 and Corollary 6.4 (l. 2108-2123, 2459-2470,
2670-2673). -/
theorem weak (hd : 1 ≤ d) (W : Interaction d R) (D : Decomposition W) {βs : ℝ} (hβ : 0 < βs) :
    ∃ εs > 0, ∀ (m : Multipliers d 1 βs) (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)],
      Tendsto Ls atTop atTop →
      (limsup (fun j => (m.scale (Ls j)).variation R) atTop < ENNReal.ofReal εs ∨
        ∀ x, 0 ≤ W.toFun x) →
      (∀ᶠ j in atTop, ∃ Γ, IsLocalGibbs hβ W (m.scale (Ls j)) Γ) ∧
      ∀ Γ : ∀ j, DensityMatrix d (Ls j),
        (∀ᶠ j in atTop, IsLocalGibbs hβ W (m.scale (Ls j)) (Γ j)) →
        (∃ c C : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ENNReal.ofReal c ≤ (Γ j).density ∧
          (Γ j).density ≤ ENNReal.ofReal C ∧
          ∀ t, ((Γ j).evolve W t).kineticDensity ≤ ENNReal.ofReal C) ∧
        (LimitsBlowUp (fun j => (Γ j).momentumMeasure) ∧
          CutBlowUp (fun j => (Γ j).momentumMeasure)) ∧
        (∀ t₀ τ : ℕ → ℝ, (∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j) →
          LimitsBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) ∧
          CutBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j))) ∧
        IteratedBlowUp (fun j => (Γ j).momentumMeasure) ∧
        ∀ T₀ > 0, ¬ ∃ c > 0, ∃ C : ℝ, ∀ K > 0,
          limsup (fun j => ⨆ t ∈ Set.Icc 0 (T₀ * Ls j), ∫⁻ p in {p | ‖p‖ ≤ K},
            ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂((Γ j).evolve W t).momentumMeasure) atTop
              ≤ ENNReal.ofReal C := by
  obtain ⟨εs, hεs, hR, H⟩ := K.exists_uniform hd W D hβ
  refine ⟨εs, hεs, fun m Ls _ hL hv => ?_⟩
  obtain ⟨c, C, hc, hU⟩ := H m
  have hW := K.ne_zero_of_decomposition D
  have hv' : ∀ᶠ j in atTop, (m.scale (Ls j)).variation R < ENNReal.ofReal εs ∨
      ∀ x, 0 ≤ W.toFun x := by
    rcases hv with h | h
    · exact (eventually_lt_of_limsup_lt h).mono fun j hj => Or.inl hj
    · exact Eventually.of_forall fun j => Or.inr h
  have hall := (hL.eventually hU).and hv'
  refine ⟨hall.mono fun j hj => (hj.1 inferInstance hj.2).1, fun Γ hG => ?_⟩
  have hb : ∀ᶠ j in atTop, ENNReal.ofReal c ≤ (Γ j).density ∧ (Γ j).density ≤ ENNReal.ofReal C ∧
      (Γ j).kineticDensity ≤ ENNReal.ofReal C ∧
      ∀ t, ((Γ j).evolve W t).kineticDensity ≤ ENNReal.ofReal C := by
    filter_upwards [hall, hG] with j hj hj'
    exact (hj.1 inferInstance hj.2).2 (Γ j) hj'
  have hbt : ∀ᶠ j in atTop, ENNReal.ofReal c ≤ (Γ j).density ∧
      (Γ j).density ≤ ENNReal.ofReal C ∧
      ∀ t, ((Γ j).evolve W t).kineticDensity ≤ ENNReal.ofReal C :=
    hb.mono fun j hj => ⟨hj.1, hj.2.1, hj.2.2.2⟩
  have hT : TightDense fun j => (Γ j).momentumMeasure :=
    L.tightDense_of_bounds _ hc (hb.mono fun j hj => ⟨hj.1, hj.2.1, hj.2.2.1⟩)
  have hB : LimitsBlowUp fun j => (Γ j).momentumMeasure :=
    K.limitsBlowUp_localGibbs hd W hR.le hW hβ m Ls hL Γ hG
      (hb.mono fun j hj => ⟨hj.2.1, hj.2.2.1⟩) hT
  have hI := F.iteratedBlowUp_of_limitsBlowUp hT hB
  refine ⟨⟨c, C, hc, hbt⟩, ⟨hB, F.cutBlowUp_of_limitsBlowUp hT hB⟩, fun t₀ τ hτ => ?_, hI,
    K.not_uniform_gaussian W Ls Γ hI⟩
  have hTa := L.tightDense_averaged Ls Γ W t₀ τ hc hτ hbt
  have hBa := F.limitsBlowUp_averaged hd W hW hL Γ t₀ τ hτ hTa
  exact ⟨hBa, F.cutBlowUp_of_limitsBlowUp hTa hBa⟩

end NYMomentum.Provider

end
