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
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixGaussian
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Defs.HomK
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.InteractionPeriodic
public import NYMomentum.Defs.IsGrandCanonical
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.PairPotential
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.IsSelfAdjointHomK
public import NYMomentum.Lib.N.BoxGibbs

/-!
# Proof of `ex_box`

The proof of `ex_box`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Proof of `NYMomentum.ex_box`: Example 7.5, the bound (l. 2741-2751). -/
theorem ex_box (W : Interaction 1 R) (h1 : ∀ x, W.periodic L x = 1) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    (∀ (n : ℕ) (X : Config 1 L n), pairPotential W X = (n.choose 2 : ℝ)) ∧
    (∃ Γ, IsGrandCanonical (homK W L β μ 0) (isSelfAdjoint_homK W L hβ μ 0) Γ) ∧
    ∀ Γ : DensityMatrix 1 L, IsGrandCanonical (homK W L β μ 0) (isSelfAdjoint_homK W L hβ μ 0) Γ →
      (∀ k, Γ.N k ≤ Real.exp (β * μ - β * ‖momentum L k‖ ^ 2 / 2)) ∧
      ∀ c, c < β / 2 → Γ.gaussian c < ∞ := by
  refine ⟨fun n X => N.pairPotential_of_periodic_eq_one W h1 X, N.box_exists W h1 hβ μ, fun Γ hΓ => ?_⟩
  have hN := N.box_N_le W h1 hβ μ hΓ le_rfl
  refine ⟨hN, fun c hc => ?_⟩
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hle : ∀ k : Mode 1, ENNReal.ofReal (Real.exp (c * ‖momentum L k‖ ^ 2) * Γ.N k) ≤
      ENNReal.ofReal (Real.exp (β * μ)) *
        ENNReal.ofReal (Real.exp (-((β / 2 - c) * ‖momentum L k‖ ^ 2))) := by
    intro k
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_left (hN k) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  refine (_root_.tsum_le_tsum hle).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (I.tsum_gaussian_lt_top (by linarith))

end NYMomentum.Provider

end
