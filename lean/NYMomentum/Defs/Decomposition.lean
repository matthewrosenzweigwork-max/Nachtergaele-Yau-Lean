module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Space

/-!
# `Decomposition`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The decomposition (6.15): `W = W₀ + W₁`, `W₀ ≥ 0`, `W₀(0) > 0`, `W₁` positive definite. No
continuity of `W₀`, `W₁` is assumed, as in the source. -/
structure Decomposition (W : Interaction d R) where
  W₀ : Space d → ℝ
  W₁ : Space d → ℝ
  sum_eq : ∀ x, W.toFun x = W₀ x + W₁ x
  nonneg : ∀ x, 0 ≤ W₀ x
  pos_zero : 0 < W₀ 0
  posDef : ∀ (n : ℕ) (x : Fin n → Space d), (Matrix.of fun i j => W₁ (x i - x j)).PosSemidef

end NYMomentum

end
