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
public import NYMomentum.Provider.ExBox

/-!
# `ex_box`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2741-2751.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Example 7.5, the bound (l. 2741-2751). If `W_L = 1`, then `V_n = n(n-1)/2`, the Gibbs state
exists, `N_p ≤ e^{βμ - β|p|²/2}`, and the Gaussian bound holds for `c < β/2`. So `L > 2R` cannot be
dropped in Theorem 1.1. -/
theorem ex_box (W : Interaction 1 R) (h1 : ∀ x, W.periodic L x = 1) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    (∀ (n : ℕ) (X : Config 1 L n), pairPotential W X = (n.choose 2 : ℝ)) ∧
    (∃ Γ, IsGrandCanonical (homK W L β μ 0) (isSelfAdjoint_homK W L hβ μ 0) Γ) ∧
    ∀ Γ : DensityMatrix 1 L, IsGrandCanonical (homK W L β μ 0) (isSelfAdjoint_homK W L hβ μ 0) Γ →
      (∀ k, Γ.N k ≤ Real.exp (β * μ - β * ‖momentum L k‖ ^ 2 / 2)) ∧
      ∀ c, c < β / 2 → Γ.gaussian c < ∞ :=
  by exact NYMomentum.Provider.ex_box W h1 hβ μ

end NYMomentum

end
