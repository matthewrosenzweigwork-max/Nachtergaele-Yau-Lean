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

/-!
# `Test`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Smooth functions on `Λⁿ`. -/
def Test (d : ℕ) (L : ℝ) (n : ℕ) : Submodule ℂ (Config d L n → ℂ) where
  carrier := {φ | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift φ)}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact ContDiff.add (f := lift a) (g := lift b) ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact contDiff_const (c := (0 : ℂ))
  smul_mem' c a h := by
    simp only [Set.mem_ofPred_eq] at *
    exact ContDiff.const_smul (f := lift a) c h

end NYMomentum

end
