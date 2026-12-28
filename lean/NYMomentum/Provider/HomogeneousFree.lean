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
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Defs.FreeInteraction
public import NYMomentum.Defs.HomK
public import NYMomentum.Defs.IsGrandCanonical
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.Space
public import NYMomentum.Support.IsSelfAdjointHomK
public import NYMomentum.Lib.I.FreeGas
public import NYMomentum.Lib.I.Existence

/-!
# Proof of `homogeneous_free`

The proof of `homogeneous_free`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Proof of `NYMomentum.homogeneous_free`: Section 7 (l. 2482-2491). -/
theorem homogeneous_free (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) :
    (∀ (L : ℝ) [Fact (0 < L)], ∃ Γ : DensityMatrix d L,
      IsGrandCanonical (homK (freeInteraction d) L β μ α) (isSelfAdjoint_homK _ L hβ μ α) Γ) ∧
    (∀ (L : ℝ) [Fact (0 < L)] (Γ : DensityMatrix d L),
      IsGrandCanonical (homK (freeInteraction d) L β μ α) (isSelfAdjoint_homK _ L hβ μ α) Γ →
      ∀ k, Γ.N k = 1 / (1 + Real.exp (β * (‖momentum L k‖ ^ 2 / 2 - ⟪α, momentum L k⟫_ℝ - μ)))) ∧
    (∀ c, 0 < c → c < β / 2 → ∃ C : ℝ, ∀ p : Space d,
      Real.exp (c * ‖p‖ ^ 2) * (1 / (1 + Real.exp (β * (‖p‖ ^ 2 / 2 - ⟪α, p⟫_ℝ - μ)))) ≤
        C * Real.exp (-(β / 2 - c) * ‖p‖ ^ 2 / 2)) ∧
    ∀ c, 0 < c → c < β / 2 → ∃ C : ℝ, ∀ (L : ℝ) [Fact (0 < L)] (Γ : DensityMatrix d L), 1 ≤ L →
      IsGrandCanonical (homK (freeInteraction d) L β μ α) (isSelfAdjoint_homK _ L hβ μ α) Γ →
      Γ.gaussian c ≤ ENNReal.ofReal C :=
  by
  refine ⟨fun L _ => ?_, fun L _ Γ hΓ k => ?_, fun c _ hc => ?_, fun c _ hc => ?_⟩
  · obtain ⟨Γ, hΓ⟩ := I.exists_localGibbs hd hβ (freeInteraction d) (fun _ => le_rfl)
      (I.constM L β μ α)
    exact ⟨Γ, I.homK_of_isLocalGibbs hβ μ α hΓ⟩
  · exact I.N_free hβ μ α (I.isLocalGibbs_of_homK hβ μ α hΓ) k
  · exact ⟨_, fun p => I.fermi_gaussian_bound μ α hc hβ p⟩
  · exact ⟨_, fun L _ Γ hL hΓ => I.gaussian_free_le hβ μ α hc hL (I.isLocalGibbs_of_homK hβ μ α hΓ)⟩

end NYMomentum.Provider

end
