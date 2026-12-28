module

public import NYMomentum.Lib.B.Insert
public import NYMomentum.Defs.Sector
public import NYMomentum.Support.SectorClosed
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Antisymmetry of contractions and alternating insertions

`contr f` maps the `(n+1)`-sector to the `n`-sector, the alternating sum
`alt f φ = ∑ⱼ (-1)^j ins j f φ` maps the `n`-sector to the `(n+1)`-sector, and on the sectors
`⟪alt f φ, Ψ⟫ = (n+1) ⟪φ, contr f Ψ⟫`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Membership in the sector, pointwise. -/
theorem mem_sector_iff (ψ : L2 d L n) :
    ψ ∈ sector d L n ↔ ∀ σ : Equiv.Perm (Fin n),
      ∀ᵐ X : Config d L n, ψ (X ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ψ X := by
  rw [sector, Submodule.mem_iInf]
  refine forall_congr' fun σ => ?_
  rw [LinearMap.mem_ker]
  change Lp.compMeasurePreserving _ (measurePreserving_perm σ) ψ -
    ((Equiv.Perm.sign σ : ℤ) : ℂ) • ψ = 0 ↔ _
  rw [sub_eq_zero, Lp.ext_iff]
  have h1 := Lp.coeFn_compMeasurePreserving ψ (measurePreserving_perm (d := d) (L := L) σ)
  have h2 := Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) ψ
  constructor
  · intro h
    filter_upwards [h, h1, h2] with X h h1 h2
    rw [h1, h2] at h
    simpa using h
  · intro h
    filter_upwards [h, h1, h2] with X h h1 h2
    rw [h1, h2]
    simpa using h

/-- Permuting the variables of an element of a sector, as an identity in `L²`. -/
theorem perm_of_mem {ψ : L2 d L n} (h : ψ ∈ sector d L n) (σ : Equiv.Perm (Fin n)) :
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_perm (d := d) (L := L) σ) ψ =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • ψ := by
  rw [sector, Submodule.mem_iInf] at h
  exact sub_eq_zero.1 (LinearMap.mem_ker.1 (h σ))

/-- A permuted vector pairs with an element of the sector up to the sign. -/
theorem inner_perm_left {Ψ : L2 d L n} (h : Ψ ∈ sector d L n) (σ : Equiv.Perm (Fin n))
    (a : L2 d L n) :
    ⟪Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_perm (d := d) (L := L) σ) a, Ψ⟫_ℂ =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ⟪a, Ψ⟫_ℂ := by
  have hs : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  have h1 : Ψ = ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_perm (d := d) (L := L) σ) Ψ := by
    rw [perm_of_mem h σ, smul_smul, hs, one_smul]
  conv_lhs => rw [h1]
  rw [inner_smul_right, LinearIsometry.inner_map_map]

/-- The contraction preserves antisymmetry. -/
theorem contr_mem (f : H1 d L) {Ψ : L2 d L (n + 1)} (h : Ψ ∈ sector d L (n + 1)) :
    contr f Ψ ∈ sector d L n := by
  rw [mem_sector_iff] at h ⊢
  intro σ
  have h0 := h (Equiv.Perm.decomposeFin.symm (0, σ))
  filter_upwards [contr_ae f Ψ, (measurePreserving_perm (d := d) (L := L) σ).quasiMeasurePreserving.ae
    (contr_ae f Ψ), ae_cons h0] with X h1 h2 h3
  rw [h1, h2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h3] with x hx
  have e : (Fin.cons x X : Config d L (n + 1)) ∘ (Equiv.Perm.decomposeFin.symm (0, σ)) =
      Fin.cons x (X ∘ σ) := by
    funext k
    cases k using Fin.cases <;> simp
  rw [e] at hx
  rw [hx]
  simp
  ring

/-- Removing one variable from a permuted configuration. -/
theorem perm_succAbove (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    ∃ τ : Equiv.Perm (Fin n), (∀ i, σ (j.succAbove i) = (σ j).succAbove (τ i)) ∧
      (-1 : ℂ) ^ (j : ℕ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (-1 : ℂ) ^ (σ j : ℕ) := by
  set ρ : Equiv.Perm (Fin (n + 1)) := (σ j).cycleRange * σ * j.cycleRange⁻¹ with hρ
  obtain ⟨⟨p, τ⟩, hp⟩ := Equiv.Perm.decomposeFin.symm.surjective ρ
  have h0 : ρ 0 = 0 := by simp [hρ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  have hp0 : p = 0 := by
    rw [← hp, Equiv.Perm.decomposeFin_symm_apply_zero] at h0
    exact h0
  subst hp0
  refine ⟨τ, fun i => ?_, ?_⟩
  · have h1 : ρ i.succ = (τ i).succ := by
      rw [← hp, Equiv.Perm.decomposeFin_symm_apply_succ]; simp
    have h2 : (σ j).cycleRange (σ (j.succAbove i)) = (τ i).succ := by
      rw [← h1, hρ]
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    rw [← Fin.cycleRange_symm_succ (σ j), ← h2, Equiv.symm_apply_apply]
  · have h3 : Equiv.Perm.sign ρ = Equiv.Perm.sign τ := by
      rw [← hp, Equiv.Perm.decomposeFin.symm_sign]; simp
    rw [← h3, hρ]
    simp only [map_mul, Equiv.Perm.sign_inv, Fin.sign_cycleRange]
    push_cast
    have : (-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (j : ℕ) = 1 := by
      rw [← mul_pow]; simp
    linear_combination (((Equiv.Perm.sign σ : ℤ) : ℂ) * (-1 : ℂ) ^ (σ j : ℕ)) * this

/-- Alternating insertion `∑ⱼ (-1)^j f(xⱼ) φ(x without xⱼ)`. -/
def alt (f : H1 d L) : L2 d L n →L[ℂ] L2 d L (n + 1) :=
  ∑ j : Fin (n + 1), ((-1 : ℂ) ^ (j : ℕ)) • ins j f

/-- `alt f φ` as a sum. -/
theorem alt_apply (f : H1 d L) (φ : L2 d L n) :
    alt f φ = ∑ j : Fin (n + 1), ((-1 : ℂ) ^ (j : ℕ)) • ins j f φ := by
  simp [alt]

/-- Pointwise formula for the alternating insertion. -/
theorem alt_ae (f : H1 d L) (φ : L2 d L n) :
    (alt f φ : Config d L (n + 1) → ℂ) =ᵐ[volume] fun X =>
      ∑ j : Fin (n + 1), (-1 : ℂ) ^ (j : ℕ) * (f (X j) * φ (X ∘ j.succAbove)) := by
  rw [alt_apply]
  have h1 := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin (n + 1)))
    (fun j => ((-1 : ℂ) ^ (j : ℕ)) • ins j f φ)
  have h2 := ae_all_iff.2 fun j : Fin (n + 1) => Lp.coeFn_smul ((-1 : ℂ) ^ (j : ℕ)) (ins j f φ)
  have h3 := ae_all_iff.2 fun j : Fin (n + 1) => ins_ae j f φ
  filter_upwards [h1, h2, h3] with X h1 h2 h3
  rw [h1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h2, Pi.smul_apply, h3, smul_eq_mul]

/-- The alternating insertion preserves antisymmetry. -/
theorem alt_mem (f : H1 d L) {φ : L2 d L n} (h : φ ∈ sector d L n) :
    alt f φ ∈ sector d L (n + 1) := by
  rw [mem_sector_iff] at h ⊢
  intro σ
  choose τ hτ hs using perm_succAbove σ
  have h4 := ae_all_iff.2 fun j : Fin (n + 1) => ae_removeNth (σ j) (h (τ j))
  filter_upwards [alt_ae f φ, (measurePreserving_perm (d := d) (L := L) σ).quasiMeasurePreserving.ae
    (alt_ae f φ), h4] with X h1 h2 h4
  rw [h1, h2, Finset.mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp σ fun j => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ((-1 : ℂ) ^ (j : ℕ) * (f (X j) * φ (X ∘ j.succAbove))))
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (X ∘ σ) ∘ j.succAbove = (X ∘ (σ j).succAbove) ∘ τ j := by
    funext i
    simp [hτ]
  rw [e, h4, Function.comp_apply]
  linear_combination (f (X (σ j)) * φ (X ∘ (σ j).succAbove)) * hs j

/-- Insertion at `j` is a permuted insertion at `0`. -/
theorem ins_eq_perm (j : Fin (n + 1)) (f : H1 d L) (φ : L2 d L n) :
    ins j f φ = Lp.compMeasurePreservingₗᵢ ℂ _
      (measurePreserving_perm (d := d) (L := L) j.cycleRange.symm) (ins 0 f φ) := by
  refine Lp.ext ((ins_ae j f φ).trans ?_)
  refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving (ins 0 f φ)
    (measurePreserving_perm (d := d) (L := L) j.cycleRange.symm)).symm
  filter_upwards [(measurePreserving_perm (d := d) (L := L)
    j.cycleRange.symm).quasiMeasurePreserving.ae (ins_ae 0 f φ)] with X hX
  have e : (X ∘ j.cycleRange.symm) ∘ Fin.succAbove 0 = X ∘ j.succAbove := by
    funext i; simp
  rw [Function.comp_apply, hX, e, Function.comp_apply, Fin.cycleRange_symm_zero]

/-- Insertion at `j` pairs with an antisymmetric function like the contraction, up to the sign. -/
theorem inner_ins_left (j : Fin (n + 1)) (f : H1 d L) (φ : L2 d L n) {Ψ : L2 d L (n + 1)}
    (h : Ψ ∈ sector d L (n + 1)) :
    ⟪ins j f φ, Ψ⟫_ℂ = (-1 : ℂ) ^ (j : ℕ) * ⟪φ, contr f Ψ⟫_ℂ := by
  rw [ins_eq_perm, inner_perm_left h, contr,
    ContinuousLinearMap.adjoint_inner_right, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  push_cast
  rfl

/-- On the sectors, `alt f` is `n+1` times the adjoint of the contraction. -/
theorem inner_alt (f : H1 d L) (φ : L2 d L n) {Ψ : L2 d L (n + 1)}
    (h : Ψ ∈ sector d L (n + 1)) :
    ⟪alt f φ, Ψ⟫_ℂ = ((n : ℂ) + 1) * ⟪φ, contr f Ψ⟫_ℂ := by
  have hj (j : Fin (n + 1)) : ⟪((-1 : ℂ) ^ (j : ℕ)) • ins j f φ, Ψ⟫_ℂ = ⟪φ, contr f Ψ⟫_ℂ := by
    rw [inner_smul_left, inner_ins_left j f φ h, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
    simp
  rw [alt_apply, sum_inner, Finset.sum_congr rfl fun j _ => hj j]
  simp

/-- Two contractions of an antisymmetric function anticommute. -/
theorem contr_contr (f g : H1 d L) {Ψ : L2 d L (n + 2)} (h : Ψ ∈ sector d L (n + 2)) :
    contr g (contr f Ψ) = -contr f (contr g Ψ) := by
  refine ext_inner_left ℂ fun χ => ?_
  have e : ins 0 f (ins 0 g χ) = Lp.compMeasurePreservingₗᵢ ℂ _
      (measurePreserving_perm (d := d) (L := L) (Equiv.swap (0 : Fin (n + 2)) 1))
      (ins 0 g (ins 0 f χ)) := by
    refine Lp.ext ?_
    have hp := (measurePreserving_perm (d := d) (L := L)
      (Equiv.swap (0 : Fin (n + 2)) 1)).quasiMeasurePreserving
    filter_upwards [ins_ae 0 f (ins 0 g χ), ae_removeNth 0 (ins_ae 0 g χ),
      Lp.coeFn_compMeasurePreserving (ins 0 g (ins 0 f χ))
        (measurePreserving_perm (d := d) (L := L) (Equiv.swap (0 : Fin (n + 2)) 1)),
      hp.ae (ins_ae 0 g (ins 0 f χ)), hp.ae (ae_removeNth 0 (ins_ae 0 f χ))] with X h1 h2 h3 h4 h5
    rw [h1, h2]
    refine Eq.trans ?_ h3.symm
    refine Eq.trans ?_ (h4.trans (congrArg _ h5)).symm
    have e2 : ((X ∘ Equiv.swap (0 : Fin (n + 2)) 1) ∘ Fin.succAbove 0) ∘ Fin.succAbove 0 =
        (X ∘ Fin.succAbove 0) ∘ Fin.succAbove 0 := by
      funext i
      have : Equiv.swap (0 : Fin (n + 2)) 1 i.succ.succ = i.succ.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (by rw [← Fin.succ_zero_eq_one]; exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))
      simp [this]
    rw [e2]
    simp
    ring
  simp only [contr, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  rw [e, inner_perm_left h, Equiv.Perm.sign_swap (by simp)]
  simp

end NYMomentum.B

end
