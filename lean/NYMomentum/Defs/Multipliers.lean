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
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus

/-!
# `Multipliers`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Multipliers of a local Gibbs state (l. 829-830): measurable, essentially bounded, with `β ≥ β_*`
almost everywhere. -/
structure Multipliers (d : ℕ) (L : ℝ) [Fact (0 < L)] (βs : ℝ) where
  ζ : Torus d L → ℝ
  ξ : Torus d L → Space d
  β : Torus d L → ℝ
  meas : Measurable ζ ∧ Measurable ξ ∧ Measurable β
  bdd : ∃ C, ∀ᵐ x, |ζ x| ≤ C ∧ ‖ξ x‖ ≤ C ∧ |β x| ≤ C
  lower : ∀ᵐ x, βs ≤ β x

end NYMomentum

end
