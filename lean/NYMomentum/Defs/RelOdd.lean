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
public import NYMomentum.Defs.Coeff
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.A.PlaneBasis

/-!
# `relOdd`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Two-particle functions of total momentum zero, that is, the odd functions of `x₁ - x₂`. -/
def relOdd (L : ℝ) [Fact (0 < L)] : Submodule ℂ (sector 1 L 2) where
  carrier := {ψ | ∀ K : Fin 2 → Mode 1, K 0 + K 1 ≠ 0 → coeff (ψ : L2 1 L 2) K = 0}
  add_mem' := by
    intro ψ φ hψ hφ K hK
    rw [Submodule.coe_add, A.coeff_add, hψ K hK, hφ K hK, add_zero]
  zero_mem' := by
    intro K _
    rw [Submodule.coe_zero, A.coeff_zero]
  smul_mem' := by
    intro c ψ hψ K hK
    rw [Submodule.coe_smul, A.coeff_smul, hψ K hK, mul_zero]

end NYMomentum

end
