module

public import NYMomentum.Defs.DensityMatrixAvgWord
public import NYMomentum.Lib.C.GaussSum
public import NYMomentum.Lib.E.Fields
public import NYMomentum.Lib.E.TraceState

/-!
# The translation average

`avgWord` is the average, over the normalized volume of the torus, of the state `X ↦ Tr(Γ X)` at a
product of letters.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- Bounded operators on Fock space. -/
abbrev Op (d : ℕ) (L : ℝ) [Fact (0 < L)] := Fock d L →L[ℂ] Fock d L

/-- The state `X ↦ Tr(Γ X)`. -/
def st (Γ : DensityMatrix d L) : Op d L →L[ℂ] ℂ := trS Γ.op Γ.pos Γ.trace_one

/-- `st` applied. -/
theorem st_apply (Γ : DensityMatrix d L) (X : Op d L) : st Γ X = (Γ.op ∘L X).trace := rfl

/-- `|Tr(Γ X)| ≤ ‖X‖`. -/
theorem norm_st_le (Γ : DensityMatrix d L) (X : Op d L) : ‖st Γ X‖ ≤ ‖X‖ :=
  norm_trace_comp_le Γ.pos Γ.trace_one X

/-- The volume of the torus. -/
theorem volume_torus : (volume : Measure (Torus d L)) Set.univ = ENNReal.ofReal (L ^ d) := by
  have hL : 0 < L := Fact.out
  rw [volume_pi, Measure.pi_univ]
  simp [AddCircle.measure_univ, ENNReal.ofReal_pow hL.le]

/-- The normalized volume of the torus. -/
def nvol (d : ℕ) (L : ℝ) [Fact (0 < L)] : Measure (Torus d L) :=
  ENNReal.ofReal ((L ^ d)⁻¹) • volume

instance : IsProbabilityMeasure (nvol d L) := ⟨by
  have hL : 0 < L := Fact.out
  have h : 0 < L ^ d := by positivity
  rw [nvol, smul_apply, volume_torus, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ h.ne', ENNReal.ofReal_one]⟩

/-- Integrals over the normalized volume. -/
theorem integral_nvol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Torus d L → E) :
    ∫ y, f y ∂nvol d L = (L ^ d)⁻¹ • ∫ y, f y := by
  have hL : 0 < L := Fact.out
  rw [nvol, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

/-- `avgWord` as an average over the normalized volume. -/
theorem avgWord_eq (Γ : DensityMatrix d L) (w : Word d) :
    Γ.avgWord w = ∫ y, st Γ (w.map (letterOp L y)).prod ∂nvol d L := by
  rw [integral_nvol, DensityMatrix.avgWord, Complex.real_smul]
  push_cast
  rfl

/-- Products of letters depend continuously on the translation. -/
theorem continuous_prod_lett (w : List (Bool × OneP d)) :
    Continuous fun y : Torus d L => (w.map (lett L y)).prod := by
  induction w with
  | nil => exact continuous_const
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (continuous_lett l).clm_comp ih

/-- Products of letters in `Word d`. -/
theorem prod_letterOp_eq (y : Torus d L) (w : Word d) :
    (w.map (letterOp L y)).prod = ((w.map fun l => (l.1, ccLp l.2)).map (lett L y)).prod := by
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => letterOp_eq y l

/-- Products of letters depend continuously on the translation. -/
theorem continuous_prod_letterOp (w : Word d) :
    Continuous fun y : Torus d L => (w.map (letterOp L y)).prod := by
  simp only [prod_letterOp_eq]
  exact continuous_prod_lett _

/-- Fock space is nontrivial. -/
theorem nontrivial_fock (hd : 1 ≤ d) : Nontrivial (Fock d L) := by
  obtain ⟨ψ, hψ⟩ := C.exists_sector_ne_zero hd L 0
  refine ⟨lp.single 2 0 ψ, 0, fun h => hψ ?_⟩
  have := congrArg (fun Ψ : Fock d L => Ψ 0) h
  simpa [lp.single_apply_self] using this

end NYMomentum.E

end
