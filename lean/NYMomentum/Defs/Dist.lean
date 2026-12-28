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
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Lift
public import NYMomentum.Defs.Test

/-!
# `Dist`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Distributions on `Λⁿ`: linear functionals bounded by finitely many derivatives. -/
structure Dist (d : ℕ) (L : ℝ) (n : ℕ) where
  toFun : Test d L n →ₗ[ℂ] ℂ
  bound : ∃ (N : ℕ) (C : ℝ), ∀ φ : Test d L n, ∀ S : ℝ,
    (∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (lift φ.1) x‖ ≤ S) → ‖toFun φ‖ ≤ C * S

end NYMomentum

end
