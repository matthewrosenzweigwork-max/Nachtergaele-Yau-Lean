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
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsMomentum
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.LocalForm
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.C.FormOps
public import NYMomentum.Lib.C.Momentum

/-!
# `localGraph`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The graph of the operator of the form: `ψ` has a momentum, and the form of `(φ, ψ)` equals `⟪φ,
g⟫` for all antisymmetric `φ` in `H¹`. -/
def localGraph {βs : ℝ} (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    Submodule ℂ (sector d L n × sector d L n) where
  carrier := {u | ∃ Dψ, IsMomentum (u.1 : L2 d L n) Dψ ∧
    ∀ (φ : sector d L n) (Dφ), IsMomentum (φ : L2 d L n) Dφ →
      localForm W m (φ : L2 d L n) (u.1 : L2 d L n) Dφ Dψ = ⟪φ, u.2⟫_ℂ}
  add_mem' := by
    rintro u v ⟨Du, hu, h⟩ ⟨Dv, hv, h'⟩
    refine ⟨Du + Dv, C.isMomentum_add hu hv, fun φ Dφ hφ => ?_⟩
    exact (C.localForm_add_right W m _ _ _ _ _ _).trans
      (by rw [h φ Dφ hφ, h' φ Dφ hφ, Prod.snd_add, inner_add_right])
  zero_mem' := by
    refine ⟨0, C.isMomentum_zero, fun φ Dφ _ => ?_⟩
    have h := C.localForm_smul_right W m 0 (φ : L2 d L n) 0 Dφ 0
    rw [zero_smul, zero_smul, zero_mul] at h
    exact h.trans (inner_zero_right _).symm
  smul_mem' := by
    rintro c u ⟨Du, hu, h⟩
    refine ⟨c • Du, C.isMomentum_smul c hu, fun φ Dφ hφ => ?_⟩
    exact (C.localForm_smul_right W m c _ _ _ _).trans
      (by rw [h φ Dφ hφ, Prod.smul_snd, inner_smul_right])

end NYMomentum

end
