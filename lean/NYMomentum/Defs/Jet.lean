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
public import NYMomentum.Defs.PartialD

/-!
# `jet`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The row `𝒥f = (Δ₁f, …, Δₙf, ∇₁f, …, ∇ₙf, f)` of (3.8). -/
def jet (f : Config d L n → ℂ) (x : Fin n → Fin d → ℝ) : Fin n ⊕ (Fin n × Fin d) ⊕ Unit → ℂ
  | .inl j => ∑ i, partialD j i (partialD j i (lift f)) x
  | .inr (.inl (j, i)) => partialD j i (lift f) x
  | .inr (.inr ()) => lift f x

end NYMomentum

end
