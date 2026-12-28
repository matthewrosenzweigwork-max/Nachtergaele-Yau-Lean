module

public import NYMomentum.Lib.E.Cutoff

/-!
# The commutator of two annihilation operators with the pair potential

The commutator of `a(f₂) a(f₁)` with the pair potential, between vectors of a sector, is the limit
of the pair term and the third-particle term with cut-off point masses.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {m n : ℕ} {R : ℝ}

/-- Multiplication by the pair potential preserves the sectors. -/
theorem mulPot_mem (W : Interaction d R) (ψ : sector d L n) :
    A.mulPot W 1 (ψ : L2 d L n) ∈ sector d L n := by
  rw [A.mem_sector_iff]
  intro σ
  rw [← A.mulPot_permOp, A.mem_sector_iff.1 ψ.2 σ, map_smul]

/-- Multiplication by the pair potential on a sector. -/
def potS (W : Interaction d R) (n : ℕ) : sector d L n →L[ℂ] sector d L n :=
  ((A.mulPot W 1).comp (sector d L n).subtypeL).codRestrict (sector d L n) (mulPot_mem W)

/-- `potS` as a function. -/
theorem coe_potS (W : Interaction d R) (ψ : sector d L n) :
    (potS W n ψ : L2 d L n) = A.mulPot W 1 (ψ : L2 d L n) := rfl

/-- The commutator of `a(f)` with the pair potential in terms of `pairOp`. -/
theorem inner_annS_comm (W : Interaction d R) (f : H1 d L) (Φ : sector d L (n + 1))
    (Ψ : sector d L (n + 2)) :
    ⟪Φ, annS (n + 1) f (potS W (n + 2) Ψ) - potS W (n + 1) (annS (n + 1) f Ψ)⟫_ℂ =
      -(((n : ℂ) + 1) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) *
        ⟪(Φ : L2 d L (n + 1)), pairOp W f (Ψ : L2 d L (n + 2))⟫_ℂ) := by
  have h := inner_comm_eq W f Φ.2 Ψ.2
  rw [Submodule.coe_inner, Submodule.coe_sub, coe_annS, coe_potS, coe_potS, coe_annS, map_smul,
    ← smul_sub, inner_smul_right, h]
  ring

/-- In the one-particle sector the commutator vanishes. -/
theorem annS_comm_zero (W : Interaction d R) (f : H1 d L) (Ψ : sector d L 1) :
    annS 0 f (potS W 1 Ψ) - potS W 0 (annS 0 f Ψ) = 0 := by
  refine ext_inner_left ℂ fun Φ => ?_
  have h := inner_comm_eq_sum W f (Φ : L2 d L 0) (Ψ : L2 d L 1)
  rw [Submodule.coe_inner, Submodule.coe_sub, coe_annS, coe_potS, coe_potS, coe_annS, map_smul,
    ← smul_sub, inner_smul_right, h, inner_zero_right]
  simp

/-- The projection of a one-particle function to the modes in `S`. -/
def proj1 (S : Finset (Mode d)) (f : H1 d L) : H1 d L := ∑ k ∈ S, ⟪pw L k, f⟫_ℂ • pw L k

/-- The projections do not increase the norm. -/
theorem norm_proj1_le (S : Finset (Mode d)) (f : H1 d L) : ‖proj1 S f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h : ‖proj1 S f‖ ^ 2 = ∑ k ∈ S, ‖⟪pw L k, f⟫_ℂ‖ ^ 2 := by
    have h1 := (orthonormal_pw (d := d) (L := L)).inner_sum (fun k => ⟪pw L k, f⟫_ℂ)
      (fun k => ⟪pw L k, f⟫_ℂ) S
    have h2 : ⟪proj1 S f, proj1 S f⟫_ℂ = ((‖proj1 S f‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [proj1] at h2 ⊢
    rw [h1] at h2
    have h3 : ∑ k ∈ S, conj ⟪pw L k, f⟫_ℂ * ⟪pw L k, f⟫_ℂ =
        ((∑ k ∈ S, ‖⟪pw L k, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun k _ => Complex.conj_mul' _
    rw [h3] at h2
    exact_mod_cast h2.symm
  rw [h]
  exact (orthonormal_pw (d := d) (L := L)).sum_inner_products_le f

/-- The projections converge to the identity. -/
theorem tendsto_proj1 (f : H1 d L) :
    Tendsto (fun S : Finset (Mode d) => proj1 S f) atTop (𝓝 f) := by
  have h := (A.torusBasis d L).hasSum_repr f
  simp only [HilbertBasis.repr_apply_apply, ← pw_eq] at h
  exact h

/-- The projection as a function. -/
theorem proj1_ae (S : Finset (Mode d)) (f : H1 d L) :
    ∀ᵐ z : Torus d L, proj1 S f z = ⟪dl S z, f⟫_ℂ := by
  have h2 : ∀ᵐ z : Torus d L, ∀ k : Mode d, pw L k z = planeWave1 L k z :=
    ae_all_iff.2 fun k => (memLp_planeWave1 k).coeFn_toLp
  have h3 : ∀ᵐ z : Torus d L, ∀ k : Mode d,
      (⟪pw L k, f⟫_ℂ • pw L k : H1 d L) z = ⟪pw L k, f⟫_ℂ * pw L k z :=
    ae_all_iff.2 fun k => Lp.coeFn_smul _ _
  have h4 : ∀ᵐ z : Torus d L, proj1 S f z = ∑ k ∈ S, (⟪pw L k, f⟫_ℂ • pw L k : H1 d L) z :=
    Lp.coeFn_fun_finsetSum S _
  filter_upwards [h2, h3, h4] with z h2 h3 h4
  rw [h4, dl, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h3, h2, inner_smul_left, Complex.conj_conj, mul_comm]

/-- `a(f) a(g) = - a(g) a(f)`, applied. -/
theorem ann_swap (f g : H1 d L) (Ψ : Fock d L) :
    annihilation f (annihilation g Ψ) = -annihilation g (annihilation f Ψ) := by
  have h := DFunLike.congr_fun (car_ann g f) Ψ
  exact eq_neg_of_add_eq_zero_left h

/-- `a(g) a(f)* = ⟪g, f⟫ - a(f)* a(g)`, applied. -/
theorem ann_cre (f g : H1 d L) (Ψ : Fock d L) :
    annihilation g ((annihilation f).adjoint Ψ) =
      ⟪g, f⟫_ℂ • Ψ - (annihilation f).adjoint (annihilation g Ψ) := by
  have h := DFunLike.congr_fun (car f g) Ψ
  exact eq_sub_of_add_eq h

/-- The integrand of the pair term with a cut-off point mass. -/
def pairI (W : Interaction d R) (S : Finset (Mode d)) (f₁ f₂ : H1 d L) (Ξ Ψ : Fock d L)
    (z : Torus d L) : ℂ :=
  conj (f₁ z) * ⟪Ξ, annihilation (wz W z f₂) (annihilation (dl S z) Ψ)⟫_ℂ

/-- The integrand of the third-particle term with a cut-off point mass. -/
def thirdI (W : Interaction d R) (S : Finset (Mode d)) (f₁ f₂ : H1 d L) (Ξ Ψ : Fock d L)
    (z : Torus d L) : ℂ :=
  ⟪annihilation (dl S z) Ξ, annihilation f₂ (annihilation (wz W z f₁) (annihilation (dl S z) Ψ)) +
    annihilation (wz W z f₂) (annihilation f₁ (annihilation (dl S z) Ψ))⟫_ℂ

/-- Fields depend continuously on their argument. -/
theorem continuous_annihilation : Continuous (annihilation : H1 d L → Fock d L →L[ℂ] Fock d L) :=
  (annL d L).continuous

/-- The third-particle term in terms of the exactly computable integrals. -/
theorem thirdI_eq (W : Interaction d R) (S : Finset (Mode d)) (f₁ f₂ : H1 d L) (Ξ Ψ : Fock d L)
    (z : Torus d L) :
    thirdI W S f₁ f₂ Ξ Ψ z =
      ⟪annihilation (dl S z) ((annihilation f₁).adjoint Ξ),
        annihilation (wz W z f₂) (annihilation (dl S z) Ψ)⟫_ℂ
      + ⟪annihilation (dl S z) Ξ,
        annihilation (wz W z f₁) (annihilation (dl S z) (annihilation f₂ Ψ))⟫_ℂ
      - conj ⟪dl S z, f₁⟫_ℂ *
        ⟪Ξ, annihilation (wz W z f₂) (annihilation (dl S z) Ψ)⟫_ℂ := by
  rw [thirdI, ann_cre, inner_sub_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    ann_swap (dl S z) f₂ Ψ, map_neg, ann_swap (wz W z f₁) f₂, neg_neg, inner_add_right,
    ann_swap f₁ (wz W z f₂), inner_neg_right]
  ring

/-- The bounded factors of the integrands are continuous. -/
theorem continuous_inner_ann (W : Interaction d R) (S : Finset (Mode d)) (f : H1 d L)
    (Ξ Ψ : Fock d L) : Continuous fun z : Torus d L =>
      ⟪Ξ, annihilation (wz W z f) (annihilation (dl S z) Ψ)⟫_ℂ := by
  have h1 : Continuous fun z : Torus d L => annihilation (wz W z f) :=
    continuous_annihilation.comp (continuous_wz W f)
  have h2 : Continuous fun z : Torus d L => annihilation (dl S z) :=
    continuous_annihilation.comp (continuous_dl S)
  exact continuous_const.inner (h1.clm_apply (h2.clm_apply continuous_const))

/-- A second continuous integrand. -/
theorem continuous_inner_ann₂ (W : Interaction d R) (S : Finset (Mode d)) (f : H1 d L)
    (Ξ Ψ : Fock d L) : Continuous fun z : Torus d L =>
      ⟪annihilation (dl S z) Ξ, annihilation (wz W z f) (annihilation (dl S z) Ψ)⟫_ℂ := by
  have h1 : Continuous fun z : Torus d L => annihilation (wz W z f) :=
    continuous_annihilation.comp (continuous_wz W f)
  have h2 : Continuous fun z : Torus d L => annihilation (dl S z) :=
    continuous_annihilation.comp (continuous_dl S)
  exact (h2.clm_apply continuous_const).inner (h1.clm_apply (h2.clm_apply continuous_const))

end NYMomentum.E

end
