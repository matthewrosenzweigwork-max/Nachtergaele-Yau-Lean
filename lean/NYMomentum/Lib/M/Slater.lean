module

public import NYMomentum.Lib.G.SectorInfinite
public import NYMomentum.Lib.H.Pure
public import NYMomentum.Lib.B.FourierNorm

/-!
# Slater determinants of plane waves

For a finite set `S` of modes there is a density matrix, the pure state of the antisymmetrized
product of the plane waves in `S`, whose occupation numbers are the indicator of `S`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- A coefficient of the antisymmetrized plane wave vanishes unless `K` is a rearrangement of `K₀`. -/
theorem exists_perm_of_coeff_ne_zero {K₀ K : Fin n → Mode d}
    (h : coeff (A.antisymm d L n (C.planeBasis d L n K₀)) K ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), K ∘ σ = K₀ := by
  by_contra h0
  push Not at h0
  refine h ?_
  rw [G.coeff_antisymm_planeBasis, Finset.sum_eq_zero fun σ _ => ?_, mul_zero]
  rw [ite_eq_right (h0 σ), mul_zero]

/-- The coefficient at `K₀` itself is `1 / n!` for pairwise distinct modes. -/
theorem coeff_antisymm_self {K₀ : Fin n → Mode d} (h : Function.Injective K₀) :
    coeff (A.antisymm d L n (C.planeBasis d L n K₀)) K₀ = (n.factorial : ℂ)⁻¹ := by
  rw [G.coeff_antisymm_planeBasis, Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    rw [ite_eq_right, mul_zero]
    intro h1
    exact hσ (Equiv.ext fun j => h (congrFun h1 j))
  · intro h1
    exact absurd (Finset.mem_univ _) h1

/-- The number of slots that carry the mode `k` in a rearrangement of an injective `K₀`. -/
theorem card_filter_perm {K₀ K : Fin n → Mode d} (h : Function.Injective K₀)
    {σ : Equiv.Perm (Fin n)} (hσ : K ∘ σ = K₀) (S : Finset (Mode d))
    (hS : ∀ k, k ∈ S ↔ ∃ j, K₀ j = k) (k : Mode d) :
    (Finset.univ.filter fun j => K j = k).card = if k ∈ S then 1 else 0 := by
  have hK : Function.Injective K := by
    have h1 : K = K₀ ∘ σ.symm := by rw [← hσ]; funext j; simp
    rw [h1]
    exact h.comp σ.symm.injective
  split_ifs with hk
  · obtain ⟨j, hj⟩ := (hS k).1 hk
    rw [Finset.card_eq_one]
    refine ⟨σ j, Finset.ext fun i => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have h2 : K (σ j) = k := (congrFun hσ j).trans hj
    exact ⟨fun h3 => hK (h3.trans h2.symm), fun h3 => h3 ▸ h2⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    refine hk ((hS k).2 ⟨σ.symm i, ?_⟩)
    rw [← hσ]
    simpa using hi

/-- **Slater determinant of plane waves**: a unit vector with occupations `1` on `S`, `0` off `S`. -/
theorem exists_slater (L : ℝ) [Fact (0 < L)] (S : Finset (Mode d)) :
    ∃ ψ : sector d L S.card, ‖ψ‖ = 1 ∧ ∀ k : Mode d,
      (⟪(lp.single 2 S.card ψ : Fock d L), occupation L k (lp.single 2 S.card ψ)⟫_ℂ).re =
        if k ∈ S then 1 else 0 := by
  set K₀ : Fin S.card → Mode d := fun j => (S.equivFin.symm j : Mode d) with hK₀
  have hi : Function.Injective K₀ := Subtype.val_injective.comp S.equivFin.symm.injective
  have hS : ∀ k, k ∈ S ↔ ∃ j, K₀ j = k := by
    intro k
    constructor
    · intro hk
      exact ⟨S.equivFin ⟨k, hk⟩, by simp [hK₀]⟩
    · rintro ⟨j, rfl⟩
      exact (S.equivFin.symm j).2
  set φ : sector d L S.card :=
    ⟨A.antisymm d L S.card (C.planeBasis d L S.card K₀), A.antisymm_mem _⟩ with hφ
  have h0 : φ ≠ 0 := by
    intro h
    have h1 := coeff_antisymm_self (L := L) hi
    have h2 : A.antisymm d L S.card (C.planeBasis d L S.card K₀) = 0 := congrArg Subtype.val h
    rw [h2, A.coeff_zero] at h1
    exact inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) h1.symm
  refine ⟨((‖φ‖⁻¹ : ℝ) : ℂ) • φ, ?_, fun k => ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  · have hn : ‖((‖φ‖⁻¹ : ℝ) : ℂ) • φ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    have h1 := B.hasSum_inner_occupation k (((‖φ‖⁻¹ : ℝ) : ℂ) • φ)
    have h2 := (C.hasSum_norm_coeff_sq
      ((((‖φ‖⁻¹ : ℝ) : ℂ) • φ : sector d L S.card) : L2 d L S.card)).mul_left
      (if k ∈ S then (1 : ℝ) else 0)
    rw [show ‖((((‖φ‖⁻¹ : ℝ) : ℂ) • φ : sector d L S.card) : L2 d L S.card)‖ = 1 from hn, one_pow,
      mul_one] at h2
    refine h1.unique (h2.congr_fun fun K => ?_)
    by_cases h3 : coeff ((((‖φ‖⁻¹ : ℝ) : ℂ) • φ : sector d L S.card) : L2 d L S.card) K = 0
    · rw [h3]; simp
    · congr 1
      rw [Submodule.coe_smul, A.coeff_smul] at h3
      obtain ⟨σ, hσ⟩ := exists_perm_of_coeff_ne_zero (right_ne_zero_of_mul h3)
      rw [card_filter_perm hi hσ S hS k]
      split_ifs <;> simp

/-- The density matrix of the Slater determinant. -/
theorem exists_slater_state (L : ℝ) [Fact (0 < L)] (S : Finset (Mode d)) :
    ∃ Γ : DensityMatrix d L, ∀ k, Γ.N k = if k ∈ S then 1 else 0 := by
  obtain ⟨ψ, h1, h2⟩ := exists_slater L S
  obtain ⟨Γ, hΓ⟩ := H.exists_isPure ψ h1
  exact ⟨Γ, fun k => (H.N_of_isPure hΓ k).trans (h2 k)⟩

end NYMomentum.M

end
