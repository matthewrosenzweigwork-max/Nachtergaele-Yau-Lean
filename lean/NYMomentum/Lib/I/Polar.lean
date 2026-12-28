module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Data.Finset.Option

/-!
# Polarization with an arbitrary base point

The symmetrization of a multilinear map is a signed sum of its diagonal values at the points
`x + ∑_{j ∈ S} h_j`. Hence a bound of the diagonal on a ball bounds the symmetrization.
-/

open Finset

public section

namespace NYMomentum.I

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- The alternating sum over the sets containing `T`. -/
theorem sum_superset {T : Finset (Fin n)} (hT : T ≠ univ) :
    ∑ S : Finset (Fin n), (if T ⊆ S then (-1 : ℂ) ^ #S else 0) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ T := by
    by_contra h
    push Not at h
    exact hT (eq_univ_iff_forall.2 h)
  have key (S : Finset (Fin n)) (hS : j ∉ S) :
      (if T ⊆ S then (-1 : ℂ) ^ #S else 0) + (if T ⊆ insert j S then (-1 : ℂ) ^ #(insert j S) else 0)
        = 0 := by
    have h1 : T ⊆ insert j S ↔ T ⊆ S := by
      refine ⟨fun h i hi => ?_, fun h => h.trans (subset_insert _ _)⟩
      rcases mem_insert.1 (h hi) with rfl | h2
      · exact absurd hi hj
      · exact h2
    simp only [h1, card_insert_of_notMem hS, pow_succ]
    split_ifs <;> ring
  refine sum_involution (fun S _ => if j ∈ S then S.erase j else insert j S) (fun S _ => ?_)
    (fun S _ _ => ?_) (fun S _ => mem_univ _) (fun S _ => ?_)
  · by_cases h : j ∈ S
    · have := key (S.erase j) (notMem_erase j S)
      rw [insert_erase h, add_comm] at this
      simpa [h] using this
    · simpa [h] using key S h
  · by_cases h : j ∈ S
    · simp only [h, ite_true]
      intro e
      have h2 := notMem_erase j S
      rw [e] at h2
      exact h2 h
    · simp only [h, ite_false]
      intro e
      exact h (e ▸ mem_insert_self j S)
  · by_cases h : j ∈ S
    · simp [h]
    · simp [h]

/-- **Polarization.** -/
theorem sum_perm_eq (Z : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ) (x : V) (h : Fin n → V) :
    ∑ σ : Equiv.Perm (Fin n), Z (fun i => h (σ i)) =
      (-1) ^ n * ∑ S : Finset (Fin n), (-1 : ℂ) ^ #S * Z fun _ => x + ∑ j ∈ S, h j := by
  classical
  let u : Option (Fin n) → V := fun o => o.elim x h
  have h1 (S : Finset (Fin n)) : (Z fun _ => x + ∑ j ∈ S, h j) =
      ∑ r : Fin n → Option (Fin n), if (∀ i, r i ∈ insertNone S) then Z fun i => u (r i) else 0 := by
    have h2 : (fun _ : Fin n => x + ∑ j ∈ S, h j) = fun _ => ∑ o ∈ insertNone S, u o := by
      funext _
      rw [sum_insertNone]
      rfl
    rw [h2]
    refine (Z.toMultilinearMap.map_sum_finset (fun _ => u) fun _ => insertNone S).trans ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext r
    simp [Fintype.mem_piFinset]
  let T : (Fin n → Option (Fin n)) → Finset (Fin n) := fun r => univ.filter fun j => ∃ i, r i = some j
  have hT (r : Fin n → Option (Fin n)) (S : Finset (Fin n)) :
      (∀ i, r i ∈ insertNone S) ↔ T r ⊆ S := by
    constructor
    · intro h j hj
      obtain ⟨i, hi⟩ := (mem_filter.1 hj).2
      exact mem_insertNone.1 (h i) j hi
    · intro h i
      refine mem_insertNone.2 fun j hj => h (mem_filter.2 ⟨mem_univ _, i, hj⟩)
  have h3 : ∑ S : Finset (Fin n), (-1 : ℂ) ^ #S * (Z fun _ => x + ∑ j ∈ S, h j) =
      ∑ r : Fin n → Option (Fin n), if T r = univ then (-1) ^ n * Z fun i => u (r i) else 0 := by
    simp only [h1, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [hT]
    have h4 : ∑ S : Finset (Fin n), (-1 : ℂ) ^ #S * (if T r ⊆ S then Z fun i => u (r i) else 0) =
        (∑ S : Finset (Fin n), if T r ⊆ S then (-1 : ℂ) ^ #S else 0) * Z fun i => u (r i) := by
      rw [sum_mul]
      exact sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [h4]
    split_ifs with h5
    · rw [h5]
      simp [univ_subset_iff]
    · rw [sum_superset h5, zero_mul]
  rw [h3, ← sum_filter, ← mul_sum, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  refine sum_bij (fun σ _ i => some (σ i)) (fun σ _ => ?_) (fun σ _ τ _ e => ?_) (fun r hr => ?_)
    fun σ _ => rfl
  · refine mem_filter.2 ⟨mem_univ _, eq_univ_iff_forall.2 fun j => mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    exact ⟨σ.symm j, by simp⟩
  · ext i
    have := congrFun e i
    simp only [Option.some.injEq] at this
    rw [this]
  · have h5 := (mem_filter.1 hr).2
    have h6 (j : Fin n) : ∃ i, r i = some j := (mem_filter.1 (eq_univ_iff_forall.1 h5 j)).2
    choose g hg using h6
    have hg1 : Function.Injective g := fun a b hab => by
      have := hg a
      rw [hab, hg b] at this
      exact (Option.some.inj this).symm
    let e := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg1)
    refine ⟨e.symm, mem_univ _, ?_⟩
    funext i
    have h7 := hg (e.symm i)
    have h8 : g (e.symm i) = i := e.apply_symm_apply i
    rw [h8] at h7
    exact h7.symm

/-- The symmetrization of a multilinear map. -/
@[expose] noncomputable def symm (Z : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ :=
  ∑ σ : Equiv.Perm (Fin n), Z.domDomCongr σ

/-- Values of the symmetrization. -/
theorem symm_apply (Z : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ) (h : Fin n → V) :
    symm Z h = ∑ σ : Equiv.Perm (Fin n), Z fun i => h (σ i) := by
  rw [symm, _root_.sum_apply]
  rfl

/-- The diagonal of the symmetrization. -/
theorem symm_diag (Z : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ) (y : V) :
    (symm Z fun _ => y) = (n.factorial : ℂ) * Z fun _ => y := by
  rw [symm_apply, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- A bound of the diagonal on a ball bounds the norm of the symmetrization. -/
theorem norm_symm_le (Z : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ) {x : V} {s B : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hZ : ∀ y, ‖y - x‖ < s → ‖Z fun _ => y‖ ≤ B) :
    ‖symm Z‖ ≤ 2 ^ n * ((n + 1) / s) ^ n * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
  by_cases hw : ∃ i, w i = 0
  · obtain ⟨i, hi⟩ := hw
    rw [(symm Z).map_coord_zero i hi, norm_zero]
    positivity
  push Not at hw
  have hw' (i : Fin n) : 0 < ‖w i‖ := norm_pos_iff.2 (hw i)
  let c : Fin n → ℝ := fun i => (n + 1) / s * ‖w i‖
  have hc (i : Fin n) : 0 < c i := by have := hw' i; positivity
  let h : Fin n → V := fun i => (c i)⁻¹ • w i
  have hh (i : Fin n) : ‖h i‖ = s / (n + 1) := by
    have := (hw' i).ne'
    simp only [h, c, norm_smul, norm_inv, Real.norm_of_nonneg (hc i).le]
    field_simp
  have h1 : symm Z w = (∏ i, c i) • symm Z h := by
    rw [← ContinuousMultilinearMap.map_smul_univ]
    congr 1
    funext i
    simp only [h, smul_smul, mul_inv_cancel₀ (hc i).ne', one_smul]
  have h2 : ‖symm Z h‖ ≤ 2 ^ n * B := by
    rw [symm_apply, sum_perm_eq Z x h, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_sum_le _ _).trans ?_
    have h3 (S : Finset (Fin n)) : ‖(-1 : ℂ) ^ #S * Z fun _ => x + ∑ j ∈ S, h j‖ ≤ B := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine hZ _ ?_
      rw [add_sub_cancel_left]
      refine (norm_sum_le _ _).trans_lt ?_
      simp only [hh, sum_const, nsmul_eq_mul]
      have h4 : (#S : ℝ) ≤ n := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin n)
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    refine (sum_le_sum fun S _ => h3 S).trans_eq ?_
    simp [card_univ]
  have h5 : ∏ i, c i = ((n + 1) / s) ^ n * ∏ i, ‖w i‖ := by
    simp only [c, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [h1, norm_smul, Real.norm_of_nonneg (prod_nonneg fun i _ => (hc i).le), h5]
  have h6 : 0 ≤ ((n + 1 : ℝ) / s) ^ n * ∏ i, ‖w i‖ :=
    mul_nonneg (by positivity) (prod_nonneg fun i _ => norm_nonneg _)
  calc _ ≤ (((n + 1 : ℝ) / s) ^ n * ∏ i, ‖w i‖) * (2 ^ n * B) := mul_le_mul_of_nonneg_left h2 h6
    _ = _ := by ring

end NYMomentum.I

end
