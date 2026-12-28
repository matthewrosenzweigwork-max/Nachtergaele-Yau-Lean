module

public import NYMomentum.Lib.B.CAR
public import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Fock operators which are a real constant on every particle number sector
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.N

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

theorem norm_diag_le {c : ℕ → ℝ} {M : ℝ} (h : ∀ n, |c n| ≤ M) (n : ℕ) :
    ‖((c n : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (sector d L n)‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans (h 0)) fun x => ?_
  change ‖((c n : ℝ) : ℂ) • x‖ ≤ M * ‖x‖
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)

/-- The operator equal to `c n` on the `n`-particle sector. -/
noncomputable def diagF (c : ℕ → ℝ) {M : ℝ} (h : ∀ n, |c n| ≤ M) : Fock d L →L[ℂ] Fock d L :=
  lp.mapCLM 2 (fun n => ((c n : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (sector d L n))
    ((abs_nonneg _).trans (h 0)) (norm_diag_le h)

theorem diagF_apply (c : ℕ → ℝ) {M : ℝ} (h : ∀ n, |c n| ≤ M) (Ψ : Fock d L) (n : ℕ) :
    diagF c h Ψ n = ((c n : ℝ) : ℂ) • Ψ n := by
  rw [diagF]; rfl

theorem diagF_adjoint (c : ℕ → ℝ) {M : ℝ} (h : ∀ n, |c n| ≤ M) :
    (diagF (d := d) (L := L) c h).adjoint = diagF c h := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun Ψ Φ => ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [diagF_apply, diagF_apply]
  refine (inner_smul_left (𝕜 := ℂ) (Ψ n) (Φ n) ((c n : ℝ) : ℂ)).trans ?_
  rw [Complex.conj_ofReal]
  exact (inner_smul_right (𝕜 := ℂ) (Ψ n) (Φ n) ((c n : ℝ) : ℂ)).symm

/-- A sector-constant operator commutes with the occupation numbers. -/
theorem diagF_comp_occupation (c : ℕ → ℝ) {M : ℝ} (h : ∀ n, |c n| ≤ M) (k : Mode d) :
    diagF (d := d) (L := L) c h ∘L occupation L k = occupation L k ∘L diagF c h := by
  refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => ?_)
  change diagF c h (occupation L k Ψ) n = occupation L k (diagF c h Ψ) n
  have h1 : diagF c h Ψ n = (((c n : ℝ) : ℂ) • Ψ) n := by rw [diagF_apply]; rfl
  rw [diagF_apply, B.occupation_congr k h1, map_smul]
  rfl

end NYMomentum.N

end
