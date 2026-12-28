module

public import NYMomentum.Lib.B.Positivity
public import NYMomentum.Defs.IsOneParticle

/-!
# The state `A ↦ Tr(Γ A)`

The functional of a density matrix on bounded operators: linearity, `|Tr(Γ A)| ≤ ‖A‖`, positivity,
normalization and cyclicity.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- `Tr(Γ A)`. -/
@[expose] noncomputable def ev (Γ : DensityMatrix d L) (A : Fock d L →L[ℂ] Fock d L) : ℂ :=
  ContinuousLinearMap.trace (Γ.op ∘L A)

/-- A density matrix is trace class. -/
theorem op_mem (Γ : DensityMatrix d L) :
    Γ.op ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge (Fock d L) (Fock d L)).finiteSubmodule :=
  Γ.pos.mem_traceClass_iff_positiveTrace_ne_top.2 (by rw [Γ.trace_one]; exact ENNReal.one_ne_top)

theorem op_comp_mem (Γ : DensityMatrix d L) (A : Fock d L →L[ℂ] Fock d L) :
    Γ.op ∘L A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge (Fock d L) (Fock d L)).finiteSubmodule :=
  TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule (op_mem Γ) A

theorem ev_add (Γ : DensityMatrix d L) (A B : Fock d L →L[ℂ] Fock d L) :
    ev Γ (A + B) = ev Γ A + ev Γ B := by
  rw [ev, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.trace_add (op_comp_mem Γ A) (op_comp_mem Γ B)]
  rfl

theorem ev_sub (Γ : DensityMatrix d L) (A B : Fock d L →L[ℂ] Fock d L) :
    ev Γ (A - B) = ev Γ A - ev Γ B := by
  rw [ev, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.trace_sub (op_comp_mem Γ A) (op_comp_mem Γ B)]
  rfl

theorem ev_smul (Γ : DensityMatrix d L) (c : ℂ) (A : Fock d L →L[ℂ] Fock d L) :
    ev Γ (c • A) = c * ev Γ A := by
  rw [ev, ContinuousLinearMap.comp_smul, ContinuousLinearMap.trace_smul]
  rfl

/-- `|Tr(Γ A)| ≤ ‖A‖`. -/
theorem norm_ev_le (Γ : DensityMatrix d L) (A : Fock d L →L[ℂ] Fock d L) : ‖ev Γ A‖ ≤ ‖A‖ := by
  have h := (ContinuousLinearMap.enorm_trace_le (Γ.op ∘L A)).trans
    (ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℂ _) Γ.op A)
  have h1 : ‖ContinuousLinearMap.id ℂ (Fock d L)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.norm_id_le
  replace h := h.trans (mul_le_mul_left (mul_le_mul_left h1 _) _)
  rw [one_mul, ← Γ.pos.positiveTrace_eq_nuclearENorm, Γ.trace_one, one_mul] at h
  exact eNorm_le_iff_norm_le.1 h

/-- `Tr Γ = 1`. -/
theorem ev_one (Γ : DensityMatrix d L) : ev Γ (ContinuousLinearMap.id ℂ (Fock d L)) = 1 := by
  rw [ev, ContinuousLinearMap.comp_id, Γ.pos.trace_eq_toReal_positiveTrace, Γ.trace_one]
  simp

/-- `Tr(Γ A* A) = Tr(A Γ A*)`, a nonnegative number. -/
theorem ev_adjoint_comp_self (Γ : DensityMatrix d L) (A : Fock d L →L[ℂ] Fock d L) :
    ev Γ (A.adjoint ∘L A) = ((A ∘L Γ.op ∘L A.adjoint).positiveTrace.toReal : ℂ) := by
  have h1 := op_comp_mem Γ A.adjoint
  have h2 : ev Γ (A.adjoint ∘L A) = (A ∘L Γ.op ∘L A.adjoint).trace :=
    (ContinuousLinearMap.trace_comp_comm A h1).symm
  rw [h2, (Γ.pos.conj_adjoint A).trace_eq_toReal_positiveTrace]
  rfl

/-- The trace of `A Γ A*` is finite. -/
theorem conj_positiveTrace_ne_top (Γ : DensityMatrix d L) (A : Fock d L →L[ℂ] Fock d L) :
    (A ∘L Γ.op ∘L A.adjoint).positiveTrace ≠ ∞ :=
  (Γ.pos.conj_adjoint A).mem_traceClass_iff_positiveTrace_ne_top.1
    (TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule A (op_comp_mem Γ A.adjoint))

/-- If `Γ C = c C Γ`, then `Tr(Γ C B) = c Tr(Γ B C)`. -/
theorem ev_comp_of_commute_scalar (Γ : DensityMatrix d L) {C : Fock d L →L[ℂ] Fock d L} {c : ℂ}
    (h : Γ.op ∘L C = c • (C ∘L Γ.op)) (B : Fock d L →L[ℂ] Fock d L) :
    ev Γ (C ∘L B) = c * ev Γ (B ∘L C) := by
  have h1 : (C ∘L (Γ.op ∘L B)).trace = ((Γ.op ∘L B) ∘L C).trace :=
    ContinuousLinearMap.trace_comp_comm C (op_comp_mem Γ B)
  have h2 : Γ.op ∘L (C ∘L B) = c • (C ∘L (Γ.op ∘L B)) := by
    rw [← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_assoc]
  rw [ev, h2, ContinuousLinearMap.trace_smul, h1]
  rfl

end NYMomentum.I

end
