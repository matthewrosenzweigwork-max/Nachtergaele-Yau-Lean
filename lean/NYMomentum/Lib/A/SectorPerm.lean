module

public import NYMomentum.Defs.Sector
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Lib.A.MulPotential

/-!
# Particle permutations and the antisymmetric projection

`permOp σ` is the unitary `ψ ↦ ψ(X ∘ σ)` of `L²(Λⁿ)`. The orthogonal projection onto the
antisymmetric sector is `(n!)⁻¹ ∑_σ sgn σ · permOp σ`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.A

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The operator `ψ ↦ ψ(X ∘ σ)`. -/
def permOp (σ : Equiv.Perm (Fin n)) : L2 d L n →L[ℂ] L2 d L n :=
  (Lp.compMeasurePreservingₗᵢ ℂ _
    (measurePreserving_perm (d := d) (L := L) σ)).toContinuousLinearMap

/-- `permOp σ ψ` is the composition of `ψ` with the permutation. -/
theorem coeFn_permOp (σ : Equiv.Perm (Fin n)) (ψ : L2 d L n) :
    permOp σ ψ =ᵐ[volume] fun X => ψ (X ∘ σ) :=
  Lp.coeFn_compMeasurePreserving ψ (measurePreserving_perm (d := d) (L := L) σ)

/-- `permOp σ` preserves inner products. -/
theorem inner_permOp (σ : Equiv.Perm (Fin n)) (ψ φ : L2 d L n) :
    ⟪permOp σ ψ, permOp σ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _
    (measurePreserving_perm (d := d) (L := L) σ)).inner_map_map ψ φ

/-- Membership in the antisymmetric sector. -/
theorem mem_sector_iff {ψ : L2 d L n} :
    ψ ∈ sector d L n ↔ ∀ σ : Equiv.Perm (Fin n),
      permOp σ ψ = ((Equiv.Perm.sign σ : ℤ) : ℂ) • ψ := by
  rw [sector, Submodule.mem_iInf]
  refine forall_congr' fun σ => ?_
  rw [LinearMap.mem_ker]
  exact sub_eq_zero

/-- Composition law of the permutation operators. -/
theorem permOp_permOp (τ σ : Equiv.Perm (Fin n)) (ψ : L2 d L n) :
    permOp τ (permOp σ ψ) = permOp (τ * σ) ψ := by
  refine Lp.ext ?_
  have h := (measurePreserving_perm (d := d) (L := L) τ).quasiMeasurePreserving.ae_eq_comp
    (coeFn_permOp σ ψ)
  filter_upwards [coeFn_permOp τ (permOp σ ψ), h, coeFn_permOp (τ * σ) ψ] with X h1 h2 h3
  rw [h1, h3]
  exact h2

/-- The squared sign is one. -/
theorem sign_mul_sign (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- The antisymmetrizer. -/
def antisymm (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) : L2 d L n →L[ℂ] L2 d L n :=
  ((n.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) • permOp σ

/-- The antisymmetrizer, applied. -/
theorem antisymm_apply (ψ : L2 d L n) :
    antisymm d L n ψ = ((n.factorial : ℂ)⁻¹) •
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) • permOp σ ψ := by
  simp [antisymm, sum_apply]

/-- The antisymmetrizer maps into the sector. -/
theorem antisymm_mem (ψ : L2 d L n) : antisymm d L n ψ ∈ sector d L n := by
  rw [mem_sector_iff]
  intro τ
  rw [antisymm_apply, map_smul, map_sum, smul_comm _ ((n.factorial : ℂ)⁻¹)]
  congr 1
  rw [Finset.smul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft τ)
      fun σ => ((Equiv.Perm.sign τ : ℤ) : ℂ) • ((Equiv.Perm.sign σ : ℤ) : ℂ) • permOp σ ψ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, permOp_permOp, smul_smul, Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul,
    Int.cast_mul, ← mul_assoc, sign_mul_sign, one_mul]

/-- Inner products of sector vectors with the antisymmetrizer. -/
theorem inner_antisymm {φ : L2 d L n} (hφ : φ ∈ sector d L n) (ψ : L2 d L n) :
    ⟪φ, antisymm d L n ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  have h : ∀ σ : Equiv.Perm (Fin n),
      ⟪φ, ((Equiv.Perm.sign σ : ℤ) : ℂ) • permOp σ ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := fun σ => by
    rw [← inner_permOp σ φ ψ, mem_sector_iff.1 hφ σ, inner_smul_left, inner_smul_right,
      map_intCast]
  rw [antisymm_apply, inner_smul_right, inner_sum, Finset.sum_congr rfl fun σ _ => h σ,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul]

/-- The antisymmetrizer is the orthogonal projection onto the sector. -/
theorem starProjection_sector (ψ : L2 d L n) :
    (sector d L n).starProjection ψ = antisymm d L n ψ := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (antisymm_mem ψ) ?_
  rw [Submodule.mem_orthogonal]
  intro φ hφ
  rw [inner_sub_right, inner_antisymm hφ, sub_self]

omit [Fact (0 < L)] in
/-- A permutation maps plane waves to plane waves. -/
theorem planeWave_comp_perm (K : Fin n → Mode d) (σ : Equiv.Perm (Fin n)) (X : Config d L n) :
    planeWave L K (X ∘ σ) = planeWave L (K ∘ σ.symm) X := by
  unfold planeWave
  congr 1
  rw [← Equiv.prod_comp σ fun j => ∏ i, AddCircle.fourier ((K ∘ σ.symm) j i) (X j i)]
  simp

/-- A permutation maps the plane-wave basis to itself. -/
theorem permOp_planeBasis (σ : Equiv.Perm (Fin n)) (K : Fin n → Mode d) :
    permOp σ (planeBasis d L n K) = planeBasis d L n (K ∘ σ.symm) := by
  refine Lp.ext ?_
  have h := (measurePreserving_perm (d := d) (L := L) σ).quasiMeasurePreserving.ae_eq_comp
    (coeFn_planeBasis (L := L) K)
  filter_upwards [coeFn_permOp σ (planeBasis d L n K), h,
    coeFn_planeBasis (L := L) (K ∘ σ.symm)] with X h1 h2 h3
  rw [h1, h3, ← planeWave_comp_perm]
  exact h2

/-- Multiplication by the pair potential commutes with permutations. -/
theorem mulPot_permOp (W : Interaction d R) (s : ℝ) (σ : Equiv.Perm (Fin n)) (ψ : L2 d L n) :
    mulPot W s (permOp σ ψ) = permOp σ (mulPot W s ψ) := by
  refine Lp.ext ?_
  have h := (measurePreserving_perm (d := d) (L := L) σ).quasiMeasurePreserving.ae_eq_comp
    (coeFn_mulPot W s ψ)
  filter_upwards [coeFn_mulPot W s (permOp σ ψ), coeFn_permOp σ ψ,
    coeFn_permOp σ (mulPot W s ψ), h] with X h1 h2 h3 h4
  rw [h1, h2, h3]
  refine Eq.trans ?_ h4.symm
  simp only [Function.comp_apply, pairPotential_comp_perm]

end NYMomentum.A

end
