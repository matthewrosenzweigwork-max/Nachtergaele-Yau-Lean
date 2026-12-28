module

public import NYMomentum.Lib.E.PairOp

/-!
# The commutator of a contraction with the pair potential

On antisymmetric functions the commutator is a multiple of `pairOp`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.E

open NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

omit [Fact (0 < L)] in
/-- Removing the first particle from a configuration. -/
theorem comp_succAbove_zero (X : Config d L (n + 1)) : X ∘ Fin.succAbove 0 = X ∘ Fin.succ := by
  funext i; simp

/-- Splitting off the interaction with the first particle. -/
theorem pairPotential_succ (W : Interaction d R) (X : Config d L (n + 1)) :
    pairPotential W X = ∑ j : Fin n, potF W j X + pairPotential W (X ∘ Fin.succ) := by
  rw [pairPotential, Fin.sum_univ_succ, pairPotential]
  congr 1
  · rw [Fin.Ioi_zero_eq_map, Finset.sum_map]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.map_succEmb_Ioi, Finset.sum_map]
    rfl

/-- The commutator of a contraction with the pair potential, tested against a vector. -/
theorem inner_comm_eq_sum (W : Interaction d R) (f : H1 d L) (Φ : L2 d L n)
    (Ψ : L2 d L (n + 1)) :
    ⟪Φ, contr f (A.mulPot W 1 Ψ) - A.mulPot W 1 (contr f Ψ)⟫_ℂ =
      ∑ j : Fin n, ⟪ins 0 f Φ, C.mulOp (potF W j) Ψ⟫_ℂ := by
  have hs : ⟪Φ, A.mulPot W 1 (contr f Ψ)⟫_ℂ = ⟪ins 0 f (A.mulPot W 1 Φ), Ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right (ins 0 f)]
    exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (A.isSelfAdjoint_mulPot (L := L) (n := n) W 1)) Φ (contr f Ψ)).symm
  have h0 : ⟪Φ, contr f (A.mulPot W 1 Ψ)⟫_ℂ = ⟪ins 0 f Φ, A.mulPot W 1 Ψ⟫_ℂ := by
    rw [contr, ContinuousLinearMap.adjoint_inner_right]
  rw [inner_sub_right, hs, h0, L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  simp_rw [C.inner_mulOp (bddMeas_potF W _)]
  rw [← integral_finsetSum _ fun j _ => C.integrable_mulOp (bddMeas_potF W j) _ _]
  refine integral_congr_ae ?_
  filter_upwards [A.coeFn_mulPot W 1 Ψ, ins_ae 0 f Φ, ins_ae 0 f (A.mulPot W 1 Φ),
    ae_removeNth 0 (A.coeFn_mulPot W 1 Φ)] with X h1 h2 h3 h4
  rw [h1, h2, h3, h4, comp_succAbove_zero, RCLike.inner_apply', RCLike.inner_apply',
    pairPotential_succ, ← Finset.sum_mul]
  simp only [map_mul, Complex.conj_ofReal, one_mul]
  push_cast
  ring

/-- A permutation moving the pair `(0, j + 1)` to `(1, 0)`. -/
theorem exists_perm (j : Fin (n + 1)) :
    ∃ σ : Equiv.Perm (Fin (n + 2)), σ 0 = 1 ∧ σ j.succ = 0 := by
  refine ⟨Equiv.swap 0 1 * Equiv.swap 1 j.succ, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (Fin.succ_ne_zero j).symm,
      Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]

/-- By antisymmetry every particle contributes the same to the commutator. -/
theorem inner_potF_eq (W : Interaction d R) (f : H1 d L) {Φ : L2 d L (n + 1)}
    (hΦ : Φ ∈ sector d L (n + 1)) {Ψ : L2 d L (n + 2)} (hΨ : Ψ ∈ sector d L (n + 2))
    (j : Fin (n + 1)) :
    ⟪ins 0 f Φ, C.mulOp (potF W j) Ψ⟫_ℂ = -⟪Φ, pairOp W f Ψ⟫_ℂ := by
  obtain ⟨σ, hσ0, hσj⟩ := exists_perm j
  obtain ⟨τ, hτ, hsgn⟩ := perm_succAbove σ 0
  rw [hσ0] at hτ hsgn
  have e1 : A.permOp σ (ins 0 f Φ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) • ins 1 f Φ := by
    refine Lp.ext ?_
    filter_upwards [A.coeFn_permOp σ (ins 0 f Φ),
      (measurePreserving_perm (d := d) (L := L) σ).quasiMeasurePreserving.ae (ins_ae 0 f Φ),
      Lp.coeFn_smul ((Equiv.Perm.sign τ : ℤ) : ℂ) (ins 1 f Φ), ins_ae 1 f Φ,
      ae_removeNth 1 ((B.mem_sector_iff Φ).1 hΦ τ)] with X h1 h2 h3 h4 h5
    have e : (X ∘ σ) ∘ Fin.succAbove 0 = (X ∘ Fin.succAbove 1) ∘ τ := by
      funext i
      simp only [Function.comp_apply]
      rw [hτ i]
    rw [h1, h2, h3, Pi.smul_apply, h4, e, h5, smul_eq_mul, Function.comp_apply, hσ0]
    ring
  have e2 : A.permOp σ (C.mulOp (potF W j) Ψ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • C.mulOp (potF W 0) Ψ := by
    refine Lp.ext ?_
    filter_upwards [A.coeFn_permOp σ (C.mulOp (potF W j) Ψ),
      (measurePreserving_perm (d := d) (L := L) σ).quasiMeasurePreserving.ae
        (C.coeFn_mulOp (bddMeas_potF W j) Ψ),
      Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) (C.mulOp (potF W 0) Ψ),
      C.coeFn_mulOp (bddMeas_potF W 0) Ψ, (B.mem_sector_iff Ψ).1 hΨ σ] with X h1 h2 h3 h4 h5
    have e : potF W j (X ∘ σ) = potF W 0 X := by
      rw [potF, potF, Function.comp_apply, Function.comp_apply, hσ0, hσj, ← A.periodic_neg,
        neg_sub]
      rfl
    rw [h1, h2, h3, Pi.smul_apply, h4, h5, e, smul_eq_mul]
    ring
  have hs : conj ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = -1 := by
    have h1 := A.sign_mul_sign σ
    have h2 : ((Equiv.Perm.sign τ : ℤ) : ℂ) = -((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      simpa using hsgn
    rw [map_intCast, h2, neg_mul, h1]
  rw [← A.inner_permOp σ, e1, e2, inner_smul_left, inner_smul_right, ← mul_assoc, hs,
    ← inner_pairOp, neg_one_mul]

/-- **The commutator with the pair potential on antisymmetric functions.** -/
theorem inner_comm_eq (W : Interaction d R) (f : H1 d L) {Φ : L2 d L (n + 1)}
    (hΦ : Φ ∈ sector d L (n + 1)) {Ψ : L2 d L (n + 2)} (hΨ : Ψ ∈ sector d L (n + 2)) :
    ⟪Φ, contr f (A.mulPot W 1 Ψ) - A.mulPot W 1 (contr f Ψ)⟫_ℂ =
      -((n : ℂ) + 1) * ⟪Φ, pairOp W f Ψ⟫_ℂ := by
  rw [inner_comm_eq_sum, Finset.sum_congr rfl fun j _ => inner_potF_eq W f hΦ hΨ j]
  simp
  ring

end NYMomentum.E

end
