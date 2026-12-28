module

public import NYMomentum.Lib.A.SectorPerm
public import NYMomentum.Lib.C.FormOperator
public import NYMomentum.Lib.C.SectorCoeff
public import NYMomentum.Lib.G.Analytic
public import NYMomentum.Support.GraphLocalK

/-!
# The weak eigenvalue equation against arbitrary test functions (tex 895-898)

The local form is invariant under permutations of the particles. A test function may therefore be
replaced by its antisymmetrization if the other argument is antisymmetric.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- The integrand of the local form at a configuration, for given values of the functions. -/
@[expose] noncomputable def formDens (W : Interaction d R) (m : Multipliers d L βs) (X : Config d L n)
    (f g : ℂ) (Df Dg : Fin n → Fin d → ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ j, ∑ i, (m.β (X j) : ℂ) * (conj (Df j i) * Dg j i)
    - (1 / 2 : ℂ) * ∑ j, ∑ i, ((m.ξ (X j)).ofLp i : ℂ) * (conj f * Dg j i + conj (Df j i) * g)
    - ∑ j, (m.ζ (X j) : ℂ) * (conj f * g)
    + ∑ i, ∑ j ∈ Finset.Ioi i,
        (((m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) : ℝ) : ℂ) * (conj f * g)

theorem localForm_eq_integral (W : Interaction d R) (m : Multipliers d L βs) (f g : L2 d L n)
    (Df Dg : Fin n → Fin d → L2 d L n) :
    localForm W m f g Df Dg =
      ∫ X, formDens W m X (f X) (g X) (fun j i => Df j i X) fun j i => Dg j i X := rfl

/-- The weighted pair interaction is invariant under permutations. -/
theorem sum_pair_comp_perm (W : Interaction d R) (m : Multipliers d L βs) (σ : Equiv.Perm (Fin n))
    (X : Config d L n) :
    ∑ i, ∑ j ∈ Finset.Ioi i, (m.β ((X ∘ σ) i) + m.β ((X ∘ σ) j)) / 2 *
        W.periodic L ((X ∘ σ) i - (X ∘ σ) j) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) := by
  set u : Fin n → Fin n → ℝ := fun i j => (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j)
    with hu
  have hs : ∀ i j, u i j = u j i := fun i j => by
    simp only [hu]
    rw [← neg_sub (X j), A.periodic_neg, add_comm]
  have h1 := A.two_mul_sum_Ioi u hs
  have h2 := A.two_mul_sum_Ioi (fun i j => u (σ i) (σ j)) fun i j => hs _ _
  have h3 : ∑ i, u (σ i) (σ i) = ∑ i, u i i := Equiv.sum_comp σ fun i => u i i
  have h4 : ∑ i, ∑ j, u (σ i) (σ j) = ∑ i, ∑ j, u i j := by
    rw [← Equiv.sum_comp σ fun i => ∑ j, u i j]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (u (σ i))
  change ∑ i, ∑ j ∈ Finset.Ioi i, u (σ i) (σ j) = ∑ i, ∑ j ∈ Finset.Ioi i, u i j
  linarith

/-- The integrand of the local form is covariant under permutations. -/
theorem formDens_perm (W : Interaction d R) (m : Multipliers d L βs) (σ : Equiv.Perm (Fin n))
    (X : Config d L n) (f g : ℂ) (Df Dg : Fin n → Fin d → ℂ) :
    formDens W m X f g (fun j => Df (σ.symm j)) (fun j => Dg (σ.symm j)) =
      formDens W m (X ∘ σ) f g Df Dg := by
  unfold formDens
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum]
  rw [sum_pair_comp_perm]
  congr 2
  · congr 1
    · congr 1
      rw [← Equiv.sum_comp σ]
      simp
    · congr 1
      rw [← Equiv.sum_comp σ]
      simp
  · rw [← Equiv.sum_comp σ]
    simp

/-- The action of a permutation on a vector field. -/
@[expose] noncomputable def permField (σ : Equiv.Perm (Fin n)) (D : Fin n → Fin d → L2 d L n) :
    Fin n → Fin d → L2 d L n := fun j i => A.permOp σ (D (σ.symm j) i)

/-- Reordering the particles is a homeomorphism. -/
@[expose] def permHomeo (σ : Equiv.Perm (Fin n)) : Config d L n ≃ₜ Config d L n where
  toFun X := X ∘ σ
  invFun X := X ∘ σ.symm
  left_inv X := by funext j; simp
  right_inv X := by funext j; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The local form is invariant under permutations of the particles. -/
theorem localForm_perm (W : Interaction d R) (m : Multipliers d L βs) (σ : Equiv.Perm (Fin n))
    (f g : L2 d L n) (Df Dg : Fin n → Fin d → L2 d L n) :
    localForm W m (A.permOp σ f) (A.permOp σ g) (permField σ Df) (permField σ Dg) =
      localForm W m f g Df Dg := by
  rw [localForm_eq_integral, localForm_eq_integral]
  have hp := (measurePreserving_perm (d := d) (L := L) σ).integral_comp
    (permHomeo (d := d) (L := L) σ).measurableEmbedding
    fun X => formDens W m X (f X) (g X) (fun j i => Df j i X) fun j i => Dg j i X
  rw [← hp]
  have hD : ∀ D : Fin n → Fin d → L2 d L n, ∀ᵐ X : Config d L n, ∀ j i,
      permField σ D j i X = D (σ.symm j) i (X ∘ σ) := fun D =>
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => A.coeFn_permOp σ _
  refine integral_congr_ae ?_
  filter_upwards [A.coeFn_permOp σ f, A.coeFn_permOp σ g, hD Df, hD Dg] with X h1 h2 h3 h4
  simp only [h1, h2, h3, h4]
  exact formDens_perm W m σ X _ _ (fun j i => Df j i (X ∘ σ)) fun j i => Dg j i (X ∘ σ)

/-- Permutations act on momenta. -/
theorem isMomentum_perm (σ : Equiv.Perm (Fin n)) {f : L2 d L n} {D : Fin n → Fin d → L2 d L n}
    (h : IsMomentum f D) : IsMomentum (A.permOp σ f) (permField σ D) := by
  intro j i K
  have h1 : ∀ g : L2 d L n, coeff (A.permOp σ g) K = coeff g (K ∘ σ) := fun g =>
    C.coeff_compPerm σ g K
  rw [permField, h1, h1, h (σ.symm j) i (K ∘ σ)]
  simp

/-- The local form as a linear functional of the second pair. -/
@[expose] noncomputable def formRight (W : Interaction d R) (m : Multipliers d L βs) (f : L2 d L n)
    (Df : Fin n → Fin d → L2 d L n) : (L2 d L n × (Fin n → Fin d → L2 d L n)) →ₗ[ℂ] ℂ where
  toFun u := localForm W m f u.1 Df u.2
  map_add' u v := C.localForm_add_right W m f u.1 v.1 Df u.2 v.2
  map_smul' c u := C.localForm_smul_right W m c f u.1 Df u.2

/-- The momentum relation as a subspace. -/
@[expose] noncomputable def momSub (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    Submodule ℂ (L2 d L n × (Fin n → Fin d → L2 d L n)) where
  carrier := {u | IsMomentum u.1 u.2}
  add_mem' hu hv := C.isMomentum_add hu hv
  zero_mem' := C.isMomentum_zero
  smul_mem' c _ hu := C.isMomentum_smul c hu

/-- **The weak equation against all test functions.** -/
theorem weakEquation (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs)
    (ψ g : sector d L n) (h : (ψ, g) ∈ (localK W m n).graph) (Dψ : Fin n → Fin d → L2 d L n)
    (hD : IsMomentum (ψ : L2 d L n) Dψ) (χ : L2 d L n) (Dχ : Fin n → Fin d → L2 d L n)
    (hχ : IsMomentum χ Dχ) :
    localForm W m χ (ψ : L2 d L n) Dχ Dψ = ⟪χ, (g : L2 d L n)⟫_ℂ := by
  rw [graph_localK hβ] at h
  obtain ⟨Dψ', hD', heq⟩ := h
  obtain rfl := C.isMomentum_unique hD' hD
  let sg : Equiv.Perm (Fin n) → ℂ := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let u : L2 d L n × (Fin n → Fin d → L2 d L n) := ((n.factorial : ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin n), sg σ • (A.permOp σ χ, permField σ Dχ)
  have hu1 : u.1 = A.antisymm d L n χ := by
    rw [A.antisymm_apply]
    simp only [u, Prod.smul_fst, Prod.fst_sum]
    rfl
  have hum : u ∈ momSub d L n :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _
      (isMomentum_perm σ hχ))
  have hf : ∀ σ : Equiv.Perm (Fin n), formRight W m (ψ : L2 d L n) Dψ'
      (A.permOp σ χ, permField σ Dχ) = sg σ * localForm W m (ψ : L2 d L n) χ Dψ' Dχ := by
    intro σ
    have h1 : A.permOp σ (ψ : L2 d L n) = sg σ • (ψ : L2 d L n) := A.mem_sector_iff.1 ψ.2 σ
    have h2 : permField σ Dψ' = sg σ • Dψ' :=
      C.isMomentum_unique (h1 ▸ isMomentum_perm σ hD) (C.isMomentum_smul (sg σ) hD)
    have h3 := localForm_perm W m σ (ψ : L2 d L n) χ Dψ' Dχ
    rw [h1, h2, ← C.localForm_conj, C.localForm_smul_right, map_mul, C.localForm_conj] at h3
    have h4 : conj (sg σ) = sg σ := map_intCast (starRingEnd ℂ) _
    rw [h4] at h3
    rw [← h3, ← mul_assoc, A.sign_mul_sign, one_mul]
    rfl
  have h5 : formRight W m (ψ : L2 d L n) Dψ' u = localForm W m (ψ : L2 d L n) χ Dψ' Dχ := by
    simp only [u, map_smul, map_sum, hf, smul_eq_mul]
    have h6 : ∀ σ : Equiv.Perm (Fin n), sg σ * (sg σ * localForm W m (ψ : L2 d L n) χ Dψ' Dχ) =
        localForm W m (ψ : L2 d L n) χ Dψ' Dχ := fun σ => by
      rw [← mul_assoc, A.sign_mul_sign, one_mul]
    rw [Finset.sum_congr rfl fun σ _ => h6 σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_mul]
  have hmem : u.1 ∈ sector d L n := hu1 ▸ A.antisymm_mem χ
  have h7 := heq ⟨u.1, hmem⟩ u.2 hum
  have h8 : localForm W m u.1 (ψ : L2 d L n) u.2 Dψ' = ⟪u.1, (g : L2 d L n)⟫_ℂ := h7
  rw [← C.localForm_conj, ← h5]
  change conj (localForm W m (ψ : L2 d L n) u.1 Dψ' u.2) = _
  rw [C.localForm_conj, h8, hu1, ← inner_conj_symm, A.inner_antisymm g.2, inner_conj_symm]

end NYMomentum.G

end
