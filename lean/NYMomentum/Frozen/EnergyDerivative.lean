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
public import NYMomentum.Defs.DensityMatrixExpect
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Defs.HomK
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsGrandCanonical
public import NYMomentum.Defs.IsPartition
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Space
public import NYMomentum.Support.IsSelfAdjointHomK
public import NYMomentum.Provider.EnergyDerivative

/-!
# `energy_derivative`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2440-2445.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Remark 6.3 (l. 2440-2445). `-∂₄ log Z_L = ⟨H⟩`; the energy is written as `⟨H + B𝒩⟩ - B⟨𝒩⟩`. -/
theorem energy_derivative (W : Interaction 3 R) (hL : 2 * R < L) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space 3,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) (l0 : ℝ) (l : Space 3) (logZ : ℝ → ℝ)
    (hZ : ∀ l4 (h4 : 0 < l4), IsPartition W L l0 l h4 (Real.exp (logZ l4))) {l4 : ℝ} (h4 : 0 < l4)
    (Γ : DensityMatrix 3 L)
    (hΓ : IsGrandCanonical (homK W L l4 (l0 / l4) (l4⁻¹ • l)) (isSelfAdjoint_homK W L h4 _ _) Γ) :
    (Summable fun k => Γ.N k) ∧ ∃ e, 0 ≤ e ∧
      Γ.expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) = ENNReal.ofReal e ∧
      HasDerivAt logZ (-(e - B * ∑' k, Γ.N k)) l4 :=
  by exact NYMomentum.Provider.energy_derivative W hL hB hS l0 l logZ hZ h4 Γ hΓ

end NYMomentum

end
