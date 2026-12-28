module

public import NYMomentum.Lib.K.Freeze

/-!
# The commutator as an average over translations

The quadratic form `bF` of the commutator with the Hamiltonian is the average over the translation
`y` of the integrand which was compared with the local form.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

theorem continuous_A2 (f₁ f₂ : Cc d) (ψ : sector d L (n + 2)) :
    Continuous fun y : Torus d L => A2 (tf L f₁ y) (tf L f₂ y) ψ := continuous_annS₂ f₁ f₂ ψ

/-- The products of two pairs of annihilation operators. -/
def gg (f₁ f₂ g₁ g₂ : Cc d) (y : Torus d L) (ψ : sector d L (n + 2)) : ℂ :=
  ⟪A2 (tf L g₁ y) (tf L g₂ y) ψ, A2 (tf L f₁ y) (tf L f₂ y) ψ⟫_ℂ

theorem continuous_gg (f₁ f₂ g₁ g₂ : Cc d) (ψ : sector d L (n + 2)) :
    Continuous fun y : Torus d L => gg f₁ f₂ g₁ g₂ y ψ :=
  (continuous_A2 g₁ g₂ ψ).inner (continuous_A2 f₁ f₂ ψ)

theorem integrable_gg (f₁ f₂ g₁ g₂ : Cc d) (ψ : sector d L (n + 2)) :
    Integrable (fun y : Torus d L => gg f₁ f₂ g₁ g₂ y ψ) (nvol d L) :=
  (continuous_gg f₁ f₂ g₁ g₂ ψ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem conj_gg (f₁ f₂ g₁ g₂ : Cc d) (y : Torus d L) (ψ : sector d L (n + 2)) :
    conj (gg f₁ f₂ g₁ g₂ y ψ) = gg g₁ g₂ f₁ f₂ y ψ := inner_conj_symm _ _

/-- Matrix elements of `pOp` on a sector. -/
theorem inner_pOp_single (f₁ f₂ g₁ g₂ : Cc d) (ψ : sector d L (n + 2)) :
    ⟪(lp.single 2 (n + 2) ψ : Fock d L), pOp L f₁ f₂ g₁ g₂ (lp.single 2 (n + 2) ψ)⟫_ℂ =
      ∫ y, gg f₁ f₂ g₁ g₂ y ψ ∂nvol d L := by
  rw [inner_pOp]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [GG_single, GG_single]
  exact (A.sectorIncl d L n).inner_map_map _ _

/-- `hI` in terms of products. -/
theorem hI_eq (W : Interaction d R) (f₁ f₂ g₁ g₂ : CcSmooth d) (y : Torus d L)
    (ψ : sector d L (n + 2)) : hI W f₁ f₂ g₁ g₂ y ψ =
      -(1 / 2 : ℂ) * (gg f₁.lap f₂.toCc g₁.toCc g₂.toCc y ψ +
        gg f₁.toCc f₂.lap g₁.toCc g₂.toCc y ψ) +
      commI W f₁.toCc f₂.toCc g₁.toCc g₂.toCc y ψ := by
  have hc : conj (-(1 / 2) : ℂ) = -(1 / 2) := by
    rw [map_neg, map_div₀, map_one, Complex.conj_ofNat]
  have hr : ∀ u v : sector d L n, ⟪u, (-(1 / 2) : ℂ) • v⟫_ℂ = -(1 / 2) * ⟪u, v⟫_ℂ :=
    fun u v => inner_smul_right u v _
  have s1 : ∀ (u v : H1 d L), A2 ((-(1 / 2) : ℂ) • u) v ψ = (-(1 / 2) : ℂ) • A2 u v ψ :=
    fun u v => by rw [A2, annS_smul, hc, map_smul, A2]
  have s2 : ∀ (u v : H1 d L), A2 u ((-(1 / 2) : ℂ) • v) ψ = (-(1 / 2) : ℂ) • A2 u v ψ :=
    fun u v => by rw [A2, annS_smul, hc, A2]
  rw [hI, s1, s2, hr, hr, gg, gg, commI, A2]
  ring

/-- `hI` is continuous in the translation. -/
theorem continuous_hI (W : Interaction d R) (f₁ f₂ g₁ g₂ : CcSmooth d) (ψ : sector d L (n + 2)) :
    Continuous fun y : Torus d L => hI W f₁ f₂ g₁ g₂ y ψ := by
  simp only [hI_eq]
  exact (continuous_const.mul ((continuous_gg _ _ _ _ ψ).add (continuous_gg _ _ _ _ ψ))).add
    (continuous_commI W _ _ _ _ ψ)

/-- **The commutator with the Hamiltonian as an average over the translations.** -/
theorem bF_eq_integral (W : Interaction d R) (f₁ f₂ g₁ g₂ : CcSmooth d) (ψ : sector d L (n + 2)) :
    bF W f₁ f₂ g₁ g₂ ψ =
      ∫ y, (hI W f₁ f₂ g₁ g₂ y ψ - conj (hI W g₁ g₂ f₁ f₂ y ψ)) ∂nvol d L := by
  have i1 := integrable_gg (L := L) f₁.lap f₂.toCc g₁.toCc g₂.toCc ψ
  have i2 := integrable_gg (L := L) f₁.toCc f₂.lap g₁.toCc g₂.toCc ψ
  have i3 := integrable_gg (L := L) f₁.toCc f₂.toCc g₁.lap g₂.toCc ψ
  have i4 := integrable_gg (L := L) f₁.toCc f₂.toCc g₁.toCc g₂.lap ψ
  have hj : ∀ a₁ a₂ b₁ b₂ : Cc d, Integrable (fun y => commI W a₁ a₂ b₁ b₂ y ψ) (nvol d L) :=
    fun a₁ a₂ b₁ b₂ => (continuous_commI W a₁ a₂ b₁ b₂ ψ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have j1 := hj f₁.toCc f₂.toCc g₁.toCc g₂.toCc
  have j2 := hj g₁.toCc g₂.toCc f₁.toCc f₂.toCc
  have j3 : Integrable (fun y => conj (commI W g₁.toCc g₂.toCc f₁.toCc f₂.toCc y ψ)) (nvol d L) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp j2
  have e : ∀ y : Torus d L, hI W f₁ f₂ g₁ g₂ y ψ - conj (hI W g₁ g₂ f₁ f₂ y ψ) =
      (1 / 2 : ℂ) * (-gg f₁.lap f₂.toCc g₁.toCc g₂.toCc y ψ
        - gg f₁.toCc f₂.lap g₁.toCc g₂.toCc y ψ + gg f₁.toCc f₂.toCc g₁.lap g₂.toCc y ψ
        + gg f₁.toCc f₂.toCc g₁.toCc g₂.lap y ψ) +
      (commI W f₁.toCc f₂.toCc g₁.toCc g₂.toCc y ψ -
        conj (commI W g₁.toCc g₂.toCc f₁.toCc f₂.toCc y ψ)) := by
    intro y
    have hc : conj (-(1 / 2) : ℂ) = -(1 / 2) := by
      rw [map_neg, map_div₀, map_one, Complex.conj_ofNat]
    rw [hI_eq, hI_eq, map_add, map_mul, map_add, conj_gg, conj_gg, hc]
    ring
  have k1 : Integrable (fun y => (1 / 2 : ℂ) * (-gg f₁.lap f₂.toCc g₁.toCc g₂.toCc y ψ
        - gg f₁.toCc f₂.lap g₁.toCc g₂.toCc y ψ + gg f₁.toCc f₂.toCc g₁.lap g₂.toCc y ψ
        + gg f₁.toCc f₂.toCc g₁.toCc g₂.lap y ψ)) (nvol d L) :=
    (((i1.neg.sub i2).add i3).add i4).const_mul (1 / 2)
  rw [integral_congr_ae (ae_of_all _ e), integral_add k1 (by exact j1.sub j3), integral_const_mul,
    integral_add (by exact (i1.neg.sub i2).add i3) i4,
    integral_add (by exact i1.neg.sub i2) i3, integral_sub (by exact i1.neg) i2, integral_neg,
    integral_sub j1 j3, integral_conj, bF, kOp]
  congr 1
  rw [← matF_apply, map_smul, map_add, map_add, map_sub, map_neg, matF_apply, matF_apply,
    matF_apply, matF_apply, inner_pOp_single, inner_pOp_single, inner_pOp_single, inner_pOp_single,
    smul_eq_mul]

end NYMomentum.K

end
