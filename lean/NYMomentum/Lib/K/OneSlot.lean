module

public import NYMomentum.Lib.I.PullThrough

/-!
# The one-particle function of a transition

For `χ` with `n` and `ψ` with `n + 1` particles, `hh χ ψ` is the one-particle function
`x ↦ ⟪χ, a_x ψ⟫`. The commutator of `a(f)` with a one-body operator is a one-particle form of `f` and
`hh χ ψ` (2264-2292).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs : ℝ}

/-- Reading the position of the only particle preserves the measure. -/
theorem measurePreserving_eval0 :
    MeasurePreserving (fun X : Config d L 1 => X 0) volume (volume : Measure (Torus d L)) :=
  volume_preserving_funUnique (Fin 1) (Torus d L)

/-- A function on the torus as a one-particle wave function. -/
def vone : H1 d L →ₗᵢ[ℂ] L2 d L 1 :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_eval0 (d := d) (L := L))

theorem vone_ae (f : H1 d L) : (vone f : Config d L 1 → ℂ) =ᵐ[volume] fun X => f (X 0) :=
  Lp.coeFn_compMeasurePreserving _ measurePreserving_eval0

theorem oneV_vone (f : H1 d L) : oneV (vone f) = f := by
  refine Lp.ext ?_
  filter_upwards [oneV_ae (vone f), measurePreserving_diag.quasiMeasurePreserving.ae (vone_ae f)]
    with x h1 h2
  rw [h1, h2]

/-- The one-particle function `x ↦ ⟪χ, a_x ψ⟫`. -/
def hh (χ : L2 d L n) : L2 d L (n + 1) →L[ℂ] L2 d L 1 :=
  (Real.sqrt (n + 1) : ℂ) • (insF 0 χ).adjoint

theorem hh_apply (χ : L2 d L n) (ψ : L2 d L (n + 1)) :
    hh χ ψ = (Real.sqrt (n + 1) : ℂ) • (insF 0 χ).adjoint ψ := rfl

/-- `⟪f, hh χ ψ⟫ = ⟪χ, a(f) ψ⟫`. -/
theorem inner_hh (f : H1 d L) (χ : L2 d L n) (ψ : L2 d L (n + 1)) :
    ⟪vone f, hh χ ψ⟫_ℂ = ⟪χ, (Real.sqrt (n + 1) : ℂ) • contr f ψ⟫_ℂ := by
  rw [hh_apply, inner_smul_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    insF_apply, oneV_vone, contr, ContinuousLinearMap.adjoint_inner_right]

/-- The same on the sectors. -/
theorem inner_hh_annS (f : H1 d L) (χ : sector d L n) (ψ : sector d L (n + 1)) :
    ⟪vone f, hh (χ : L2 d L n) ψ⟫_ℂ = ⟪χ, annS n f ψ⟫_ℂ := by
  rw [inner_hh, Submodule.coe_inner, coe_annS]

/-- Two one-particle functions with the same products agree. -/
theorem ext_vone {u v : L2 d L 1} (h : ∀ f : H1 d L, ⟪vone f, u⟫_ℂ = ⟪vone f, v⟫_ℂ) : u = v := by
  refine ext_inner_left ℂ fun w => ?_
  have hw : vone (oneV w) = w := by
    have h1 : oneV (vone (oneV w)) = oneV w := oneV_vone _
    have h2 : ‖vone (oneV w) - w‖ = 0 := by
      have h3 := inner_oneV (vone (oneV w) - w) (vone (oneV w) - w)
      rw [map_sub, h1, sub_self, inner_zero_left] at h3
      exact norm_eq_zero.2 (inner_self_eq_zero.1 h3.symm)
    exact sub_eq_zero.1 (norm_eq_zero.1 h2)
  rw [← hw, h]

/-- Exchanging an annihilation operator (2264-2292). -/
theorem hh_annS (f : H1 d L) (χ : sector d L n) (ψ : sector d L (n + 2)) :
    hh (χ : L2 d L n) (annS (n + 1) f ψ : L2 d L (n + 1)) =
      -hh (creS n f χ : L2 d L (n + 1)) (ψ : L2 d L (n + 2)) := by
  refine ext_vone fun u => ?_
  rw [inner_hh_annS, inner_neg_right, inner_hh_annS, inner_creS,
    eq_neg_of_add_eq_zero_left (annS_annS f u ψ), inner_neg_right]

/-- The one-particle function is bounded. -/
theorem norm_hh_le (χ : L2 d L n) (ψ : L2 d L (n + 1)) :
    ‖hh χ ψ‖ ≤ Real.sqrt (n + 1) * (‖χ‖ * ‖ψ‖) := by
  have h1 : ‖insF 0 χ‖ ≤ ‖χ‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  rw [hh_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  refine ((insF 0 χ).adjoint.le_opNorm ψ).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  gcongr

/-- Momentum of the one-particle function. -/
theorem isMomentum_hh (χ : L2 d L n) {ψ : L2 d L (n + 1)}
    {D : Fin (n + 1) → Fin d → L2 d L (n + 1)} (h : IsMomentum ψ D) :
    IsMomentum (hh χ ψ) fun _ i => hh χ (D 0 i) :=
  C.isMomentum_smul _ (isMomentum_adjoint_insF 0 χ h)

/-- Momentum of `a(f) ψ`. -/
theorem isMomentum_annS (f : H1 d L) {ψ : sector d L (n + 1)}
    {D : Fin (n + 1) → Fin d → L2 d L (n + 1)} (h : IsMomentum (ψ : L2 d L (n + 1)) D) :
    IsMomentum (annS n f ψ : L2 d L n)
      fun s i => (Real.sqrt (n + 1) : ℂ) • contr f (D s.succ i) := by
  rw [coe_annS]
  have h1 := isMomentum_adjoint_ins 0 f h
  simp only [Fin.succAbove_zero] at h1
  exact C.isMomentum_smul _ h1

/-- Exchanging an annihilation operator, for the momenta. -/
theorem hh_annS_momentum (f : H1 d L) (χ : sector d L n) {ψ : sector d L (n + 2)}
    {D : Fin (n + 2) → Fin d → L2 d L (n + 2)} (h : IsMomentum (ψ : L2 d L (n + 2)) D) (i : Fin d) :
    hh (χ : L2 d L n) ((Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) • contr f (D (Fin.succ 0) i)) =
      -hh (creS n f χ : L2 d L (n + 1)) (D 0 i) := by
  have h1 := isMomentum_hh (χ : L2 d L n) (isMomentum_annS f h)
  have h2 := C.isMomentum_smul (-1) (isMomentum_hh (creS n f χ : L2 d L (n + 1)) h)
  rw [hh_annS] at h1
  rw [neg_one_smul] at h2
  have h3 := congrFun (congrFun (C.isMomentum_unique h1 h2) 0) i
  rw [h3, Pi.smul_apply, Pi.smul_apply, neg_one_smul]

/-- The local form as the free form and the interaction. -/
theorem localForm_split {R : ℝ} (W : Interaction d R) (m : Multipliers d L βs) (f g : L2 d L n)
    (Df Dg : Fin n → Fin d → L2 d L n) :
    localForm W m f g Df Dg = localForm (freeInteraction d) m f g Df Dg +
      ⟪f, C.mulOp (C.symV W m) g⟫_ℂ := by
  rw [C.localForm_eq, C.localForm_eq (freeInteraction d), inner_symV_free, add_zero]

/-- The free form on one insertion, up to the sign of the slot. -/
theorem free_ins (m : Multipliers d L βs) (f : H1 d L) {Df : Fin 1 → Fin d → L2 d L 1}
    {χ : L2 d L n} {Dχ : Fin n → Fin d → L2 d L n} {ψ : L2 d L (n + 1)}
    (hψ : ψ ∈ sector d L (n + 1)) {D : Fin (n + 1) → Fin d → L2 d L (n + 1)} (hD : IsMomentum ψ D)
    (j : Fin (n + 1)) :
    localForm (freeInteraction d) m ψ (ins j f χ) D (insD j (vone f) Df χ Dχ) =
      (-1 : ℂ) ^ (j : ℕ) *
        (localForm (freeInteraction d) m ((insF 0 χ).adjoint ψ) (vone f)
          (fun _ i => (insF 0 χ).adjoint (D 0 i)) Df +
        localForm (freeInteraction d) m (contr f ψ) χ (fun s i => contr f (D s.succ i)) Dχ) := by
  have hsm : ∀ {k : ℕ} (c : ℂ) (u v : L2 d L k) (Du Dv : Fin k → Fin d → L2 d L k),
      localForm (freeInteraction d) m (c • u) v (c • Du) Dv =
        conj c * localForm (freeInteraction d) m u v Du Dv := by
    intro k c u v Du Dv
    rw [← C.localForm_conj, C.localForm_smul_right, map_mul, C.localForm_conj]
  have hc : conj ((-1 : ℂ) ^ (j : ℕ)) = (-1 : ℂ) ^ (j : ℕ) := by simp
  have e1 : (insF j χ).adjoint ψ = ((-1 : ℂ) ^ (j : ℕ)) • (insF 0 χ).adjoint ψ := by
    refine ext_inner_left ℂ fun u => ?_
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, insF_apply, insF_apply, inner_ins_left j _ _ hψ,
      inner_ins_left 0 _ _ hψ]
    simp
  have e2 : (ins j f).adjoint ψ = ((-1 : ℂ) ^ (j : ℕ)) • contr f ψ := by
    refine ext_inner_left ℂ fun u => ?_
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_ins_left j _ _ hψ]
  have h1 := isMomentum_adjoint_insF j χ hD
  have h1' := C.isMomentum_smul ((-1 : ℂ) ^ (j : ℕ)) (isMomentum_adjoint_insF 0 χ hD)
  have h2 := isMomentum_adjoint_ins j f hD
  have h2' := C.isMomentum_smul ((-1 : ℂ) ^ (j : ℕ)) (isMomentum_adjoint_ins 0 f hD)
  have e3 : (ins 0 f).adjoint ψ = contr f ψ := rfl
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h2'
  have k1 := C.isMomentum_unique h1 h1'
  have k2 := C.isMomentum_unique h2 h2'
  have h := localForm_insD m j ψ D (vone f) Df χ Dχ
  rw [oneV_vone] at h
  rw [h, e1, e2, k1, k2, hsm, hsm, hc]
  simp only [Fin.succAbove_zero]
  rw [mul_add]
  rfl

/-- Values of the free form against a fixed function. -/
def freeVal (m : Multipliers d L βs) (ψ : L2 d L n) (D : Fin n → Fin d → L2 d L n) :
    Submodule ℂ (L2 d L n × ℂ) where
  carrier := {u | ∃ Du, IsMomentum u.1 Du ∧ localForm (freeInteraction d) m ψ u.1 D Du = u.2}
  add_mem' := by
    rintro u v ⟨Du, hu, h⟩ ⟨Dv, hv, h'⟩
    exact ⟨Du + Dv, C.isMomentum_add hu hv, (C.localForm_add_right _ m _ _ _ _ _ _).trans
      (by rw [h, h', Prod.snd_add])⟩
  zero_mem' := by
    refine ⟨0, C.isMomentum_zero, ?_⟩
    have h := C.localForm_smul_right (freeInteraction d) m 0 ψ 0 D 0
    rw [zero_smul, zero_smul, zero_mul] at h
    exact h
  smul_mem' := by
    rintro c u ⟨Du, hu, h⟩
    exact ⟨c • Du, C.isMomentum_smul c hu, (C.localForm_smul_right _ m c _ _ _ _).trans
      (by rw [h, Prod.smul_snd, smul_eq_mul])⟩

/-- `a(f)* χ` lies in `H¹`. -/
theorem exists_isMomentum_creS (f : H1 d L) {Df : Fin 1 → Fin d → L2 d L 1}
    (hf : IsMomentum (vone f) Df) {χ : sector d L n} {Dχ : Fin n → Fin d → L2 d L n}
    (hχ : IsMomentum (χ : L2 d L n) Dχ) :
    ∃ Dφ, IsMomentum (creS n f χ : L2 d L (n + 1)) Dφ := by
  have h : ∀ s : Finset (Fin (n + 1)), ∃ Dφ,
      IsMomentum (∑ j ∈ s, ((-1 : ℂ) ^ (j : ℕ)) • ins j f (χ : L2 d L n)) Dφ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by rw [Finset.sum_empty]; exact C.isMomentum_zero⟩
    | insert j s hj ih =>
      obtain ⟨D, hD⟩ := ih
      have h1 := isMomentum_insD j hf hχ
      rw [oneV_vone] at h1
      rw [Finset.sum_insert hj]
      exact ⟨_, C.isMomentum_add (C.isMomentum_smul _ h1) hD⟩
  obtain ⟨D, hD⟩ := h Finset.univ
  refine ⟨((Real.sqrt (n + 1) : ℂ)⁻¹) • D, ?_⟩
  rw [coe_creS, alt_apply]
  exact C.isMomentum_smul _ hD

/-- **The free form on `a(f)* χ`** (2264-2292). -/
theorem free_creS (m : Multipliers d L βs) (f : H1 d L) {Df : Fin 1 → Fin d → L2 d L 1}
    (hf : IsMomentum (vone f) Df) {χ : sector d L n} {Dχ : Fin n → Fin d → L2 d L n}
    (hχ : IsMomentum (χ : L2 d L n) Dχ) {ψ : sector d L (n + 1)}
    {D : Fin (n + 1) → Fin d → L2 d L (n + 1)} (hD : IsMomentum (ψ : L2 d L (n + 1)) D)
    {Dφ : Fin (n + 1) → Fin d → L2 d L (n + 1)}
    (hφ : IsMomentum (creS n f χ : L2 d L (n + 1)) Dφ) :
    localForm (freeInteraction d) m (creS n f χ : L2 d L (n + 1)) (ψ : L2 d L (n + 1)) Dφ D =
      localForm (freeInteraction d) m (vone f) (hh (χ : L2 d L n) ψ) Df
        (fun _ i => hh (χ : L2 d L n) (D 0 i)) +
      localForm (freeInteraction d) m (χ : L2 d L n) (annS n f ψ : L2 d L n) Dχ
        (fun s i => (Real.sqrt (n + 1) : ℂ) • contr f (D s.succ i)) := by
  set c : ℂ := localForm (freeInteraction d) m ((insF 0 (χ : L2 d L n)).adjoint (ψ : L2 d L (n + 1)))
      (vone f) (fun _ i => (insF 0 (χ : L2 d L n)).adjoint (D 0 i)) Df +
    localForm (freeInteraction d) m (contr f (ψ : L2 d L (n + 1))) (χ : L2 d L n)
      (fun s i => contr f (D s.succ i)) Dχ with hc
  have h1 : ∑ j : Fin (n + 1), ((-1 : ℂ) ^ (j : ℕ)) • ((ins j f (χ : L2 d L n) : L2 d L (n + 1)),
      (-1 : ℂ) ^ (j : ℕ) * c) ∈ freeVal m (ψ : L2 d L (n + 1)) D := by
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have h2 := isMomentum_insD j hf hχ
    rw [oneV_vone] at h2
    exact ⟨_, h2, free_ins m f ψ.2 hD j⟩
  have h2 := Submodule.smul_mem _ ((Real.sqrt (n + 1) : ℂ)⁻¹) h1
  obtain ⟨Du, hu, h3⟩ := h2
  have e1 : (((Real.sqrt (n + 1) : ℂ)⁻¹) • ∑ j : Fin (n + 1), ((-1 : ℂ) ^ (j : ℕ)) •
      ((ins j f (χ : L2 d L n) : L2 d L (n + 1)), (-1 : ℂ) ^ (j : ℕ) * c)).1 =
      (creS n f χ : L2 d L (n + 1)) := by
    rw [Prod.smul_fst, Prod.fst_sum, coe_creS, alt_apply]
    rfl
  have e2 : (((Real.sqrt (n + 1) : ℂ)⁻¹) • ∑ j : Fin (n + 1), ((-1 : ℂ) ^ (j : ℕ)) •
      ((ins j f (χ : L2 d L n) : L2 d L (n + 1)), (-1 : ℂ) ^ (j : ℕ) * c)).2 =
      (Real.sqrt (n + 1) : ℂ) * c := by
    rw [Prod.smul_snd, Prod.snd_sum]
    have h4 : ∀ j : Fin (n + 1), (((-1 : ℂ) ^ (j : ℕ)) •
        ((ins j f (χ : L2 d L n) : L2 d L (n + 1)), (-1 : ℂ) ^ (j : ℕ) * c)).2 = c := by
      intro j
      rw [Prod.smul_snd, smul_eq_mul, ← mul_assoc, ← mul_pow]
      simp
    rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, smul_eq_mul, Nat.cast_add, Nat.cast_one, ← sqrt_mul n]
    field_simp [sqrt_ne n]
  rw [e1] at hu h3
  rw [e2] at h3
  rw [C.isMomentum_unique hφ hu, ← C.localForm_conj, h3, map_mul, Complex.conj_ofReal, hc, map_add,
    C.localForm_conj, C.localForm_conj, mul_add, ← C.localForm_smul_right, ← C.localForm_smul_right,
    coe_annS]
  rfl

end NYMomentum.K

end
