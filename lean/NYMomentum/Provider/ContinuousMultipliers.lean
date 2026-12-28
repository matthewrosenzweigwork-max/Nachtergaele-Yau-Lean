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
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus

/-!
# Proof of `continuous_multipliers`

The proof of `continuous_multipliers`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.continuous_multipliers`: Section 3.1 (l. 865-867). -/
theorem continuous_multipliers (ζ : Torus d 1 → ℝ) (ξ : Torus d 1 → Space d) (β : Torus d 1 → ℝ)
    (hζ : Continuous ζ) (hξ : Continuous ξ) (hβ : Continuous β) (h : ∀ x, 0 < β x) :
    ∃ βs > 0, ∃ m : Multipliers d 1 βs, m.ζ = ζ ∧ m.ξ = ξ ∧ m.β = β := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hβ.continuousOn
  have hg : Continuous fun x => |ζ x| + ‖ξ x‖ + |β x| := (hζ.abs.add hξ.norm).add hβ.abs
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
  refine ⟨β x₀, h x₀, ⟨ζ, ξ, β, ⟨hζ.measurable, hξ.measurable, hβ.measurable⟩, ?_, ?_⟩, rfl, rfl,
    rfl⟩
  · refine ⟨|ζ x₁| + ‖ξ x₁‖ + |β x₁|, ae_of_all _ fun x => ?_⟩
    have h1 : |ζ x| + ‖ξ x‖ + |β x| ≤ |ζ x₁| + ‖ξ x₁‖ + |β x₁| := hx₁ (Set.mem_univ x)
    have := abs_nonneg (ζ x)
    have := norm_nonneg (ξ x)
    have := abs_nonneg (β x)
    exact ⟨by linarith, by linarith, by linarith⟩
  · exact ae_of_all _ fun x => hx₀ (Set.mem_univ x)

end NYMomentum.Provider

end
