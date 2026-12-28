module

public import NYMomentum.Lib.B.SectorTrace
public import NYMomentum.Lib.E.CommLimit

/-!
# The limit of the cut-off integrals

The sum of the pair term and the third-particle term with cut-off point masses converges to the
commutator of `a(f₂) a(f₁)` with the pair potential, with a bound that does not depend on the
cutoff.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {m n : ℕ} {R : ℝ}

/-- The cut-off form of the commutator of one annihilation operator with the pair potential. -/
theorem third_limit (W : Interaction d R) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : H1 d L) (Φ : sector d L n) (Ψ : sector d L (n + 1)),
      (∀ S : Finset (Mode d), ‖∫ z, ⟪annihilation (dl S z) (lp.single 2 n Φ : Fock d L),
        annihilation (wz W z f) (annihilation (dl S z) (lp.single 2 (n + 1) Ψ))⟫_ℂ‖ ≤
          C * ‖f‖ * ‖Φ‖ * ‖Ψ‖) ∧
      Tendsto (fun S : Finset (Mode d) => ∫ z, ⟪annihilation (dl S z)
        (lp.single 2 n Φ : Fock d L),
        annihilation (wz W z f) (annihilation (dl S z) (lp.single 2 (n + 1) Ψ))⟫_ℂ) atTop
        (𝓝 (-⟪Φ, annS n f (potS W (n + 1) Ψ) - potS W n (annS n f Ψ)⟫_ℂ)) := by
  cases n with
  | zero =>
    refine ⟨0, le_rfl, fun f Φ Ψ => ?_⟩
    have e : annS 0 f (potS W (0 + 1) Ψ) - potS W 0 (annS 0 f Ψ) = 0 := annS_comm_zero W f Ψ
    refine ⟨fun S => ?_, ?_⟩
    · simp [annihilation_single_zero]
    · rw [e, inner_zero_right, neg_zero]
      simp [annihilation_single_zero]
  | succ m =>
    set c : ℂ := ((m : ℂ) + 1) * (Real.sqrt ((m + 1 : ℕ) + 1) : ℂ)
    set M := ‖(C.mulOp (potF W 0) : L2 d L (m + 2) →L[ℂ] L2 d L (m + 2))‖
    refine ⟨‖c‖ * M, by positivity, fun f Φ Ψ => ⟨fun S => ?_, ?_⟩⟩
    · rw [integral_third_dl, norm_mul]
      calc ‖c‖ * ‖⟪cutP S (Φ : L2 d L (m + 1)), pairOp W f (cutP S (Ψ : L2 d L (m + 2)))⟫_ℂ‖
          ≤ ‖c‖ * (M * ‖f‖ * ‖Φ‖ * ‖Ψ‖) := by
            gcongr
            refine (norm_inner_pairOp_le W f _ _).trans ?_
            gcongr
            · exact norm_cutP_le S _
            · exact norm_cutP_le S _
        _ = _ := by ring
    · simp_rw [integral_third_dl]
      rw [inner_annS_comm, neg_neg]
      exact ((tendsto_cutP _).inner (((pairOp W f).continuous.tendsto _).comp
        (tendsto_cutP _))).const_mul c

/-- The commutator of `a(f₂) a(f₁)` with the pair potential. -/
def commS (W : Interaction d R) (f₁ f₂ : H1 d L) (ψ : sector d L (m + 2)) : sector d L m :=
  annS m f₂ (annS (m + 1) f₁ (potS W (m + 2) ψ)) - potS W m (annS m f₂ (annS (m + 1) f₁ ψ))

/-- `annS f annS g = - annS g annS f`. -/
theorem annS_swap (f g : H1 d L) (ψ : sector d L (m + 2)) :
    annS m f (annS (m + 1) g ψ) = -annS m g (annS (m + 1) f ψ) :=
  eq_neg_of_add_eq_zero_left (annS_annS g f ψ)

/-- **The commutator as a limit of cut-off integrals**, with a uniform bound. -/
theorem tendsto_comm (W : Interaction d R) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f₁ f₂ : H1 d L) (Ξ : sector d L m) (ψ : sector d L (m + 2)),
      (∀ S : Finset (Mode d), ‖∫ z, (pairI W S f₁ f₂ (lp.single 2 m Ξ) (lp.single 2 (m + 2) ψ) z +
        thirdI W S f₁ f₂ (lp.single 2 m Ξ) (lp.single 2 (m + 2) ψ) z)‖ ≤
          C * ‖f₁‖ * ‖f₂‖ * ‖Ξ‖ * ‖ψ‖) ∧
      Tendsto (fun S : Finset (Mode d) => ∫ z,
        (pairI W S f₁ f₂ (lp.single 2 m Ξ) (lp.single 2 (m + 2) ψ) z +
        thirdI W S f₁ f₂ (lp.single 2 m Ξ) (lp.single 2 (m + 2) ψ) z)) atTop
        (𝓝 ⟪Ξ, commS W f₁ f₂ ψ⟫_ℂ) := by
  obtain ⟨C1, hC1, h1⟩ := third_limit (L := L) W (m + 1)
  obtain ⟨C2, hC2, h2⟩ := third_limit (L := L) W m
  set c : ℂ := (Real.sqrt (m + 1) : ℂ) * (Real.sqrt ((m + 1 : ℕ) + 1) : ℂ)
  set M := ‖(C.mulOp (potF W 0) : L2 d L (m + 2) →L[ℂ] L2 d L (m + 2))‖
  refine ⟨C1 + C2 + 2 * (‖c‖ * M), by positivity, fun f₁ f₂ Ξ ψ => ?_⟩
  -- the part with the projection of `f₁`
  have key : ∀ S : Finset (Mode d), ∫ z,
      (pairI W S f₁ f₂ (lp.single 2 m Ξ) (lp.single 2 (m + 2) ψ) z +
        thirdI W S f₁ f₂ (lp.single 2 m Ξ) (lp.single 2 (m + 2) ψ) z) =
      (∫ z, ⟪annihilation (dl S z) (lp.single 2 (m + 1) (creS m f₁ Ξ) : Fock d L),
        annihilation (wz W z f₂) (annihilation (dl S z) (lp.single 2 (m + 2) ψ))⟫_ℂ)
      + (∫ z, ⟪annihilation (dl S z) (lp.single 2 m Ξ : Fock d L),
        annihilation (wz W z f₁) (annihilation (dl S z) (lp.single 2 (m + 1)
          (annS (m + 1) f₂ ψ)))⟫_ℂ)
      + c * ⟪ins 0 (f₁ - proj1 S f₁) (Ξ : L2 d L m),
          pairOp W f₂ (cutP S (ψ : L2 d L (m + 2)))⟫_ℂ := by
    intro S
    have hc1 := (continuous_inner_ann₂ W S f₂ (lp.single 2 (m + 1) (creS m f₁ Ξ))
      (lp.single 2 (m + 2) ψ)).integrable_of_hasCompactSupport (μ := volume)
      (HasCompactSupport.of_compactSpace _)
    have hc2 := (continuous_inner_ann₂ W S f₁ (lp.single 2 m Ξ)
      (lp.single 2 (m + 1) (annS (m + 1) f₂ ψ))).integrable_of_hasCompactSupport (μ := volume)
      (HasCompactSupport.of_compactSpace _)
    have hc3 := continuous_inner_ann W S f₂ (lp.single 2 m Ξ) (lp.single 2 (m + 2) ψ)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc3.continuousOn
    have hc4 : Integrable (fun z => conj ((f₁ - proj1 S f₁) z) * ⟪(lp.single 2 m Ξ : Fock d L),
        annihilation (wz W z f₂) (annihilation (dl S z) (lp.single 2 (m + 2) ψ))⟫_ℂ) :=
      (((Lp.memLp (f₁ - proj1 S f₁)).star).integrable one_le_two).mul_bdd (c := B)
        hc3.aestronglyMeasurable (Eventually.of_forall fun z => hB z (Set.mem_univ z))
    rw [← integral_pair_dl, ← integral_add hc1 hc2, ← integral_add (by exact hc1.add hc2) hc4]
    refine integral_congr_ae ?_
    filter_upwards [proj1_ae S f₁, Lp.coeFn_sub f₁ (proj1 S f₁)] with z h3 h4
    rw [pairI, thirdI_eq, h4, Pi.sub_apply, h3, map_sub, creation_single, annihilation_single_succ f₂ ψ]
    ring
  have hcr : ‖creS m f₁ Ξ‖ ≤ ‖f₁‖ * ‖Ξ‖ := norm_creS_le _ _
  have han : ‖annS (m + 1) f₂ ψ‖ ≤ ‖f₂‖ * ‖ψ‖ := norm_annS_le _ _
  have hr : ∀ S : Finset (Mode d), ‖c * ⟪ins 0 (f₁ - proj1 S f₁) (Ξ : L2 d L m),
      pairOp W f₂ (cutP S (ψ : L2 d L (m + 2)))⟫_ℂ‖ ≤
      ‖c‖ * (M * ‖f₂‖ * (‖f₁ - proj1 S f₁‖ * ‖Ξ‖) * ‖ψ‖) := by
    intro S
    rw [norm_mul]
    gcongr
    refine (norm_inner_pairOp_le W f₂ _ _).trans ?_
    rw [norm_ins]
    gcongr
    · exact le_rfl
    · exact norm_cutP_le S _
  constructor
  · intro S
    rw [key]
    have h3 := (h1 f₂ (creS m f₁ Ξ) ψ).1 S
    have h4 := (h2 f₁ Ξ (annS (m + 1) f₂ ψ)).1 S
    have h5 : ‖f₁ - proj1 S f₁‖ ≤ 2 * ‖f₁‖ := by
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_proj1_le S f₁]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add h3 h4)) (hr S)).trans ?_
    calc C1 * ‖f₂‖ * ‖creS m f₁ Ξ‖ * ‖ψ‖ + C2 * ‖f₁‖ * ‖Ξ‖ * ‖annS (m + 1) f₂ ψ‖ +
          ‖c‖ * (M * ‖f₂‖ * (‖f₁ - proj1 S f₁‖ * ‖Ξ‖) * ‖ψ‖)
        ≤ C1 * ‖f₂‖ * (‖f₁‖ * ‖Ξ‖) * ‖ψ‖ + C2 * ‖f₁‖ * ‖Ξ‖ * (‖f₂‖ * ‖ψ‖) +
          ‖c‖ * (M * ‖f₂‖ * (2 * ‖f₁‖ * ‖Ξ‖) * ‖ψ‖) := by gcongr
      _ = _ := by ring
  · simp_rw [key]
    have h3 : Tendsto (fun S : Finset (Mode d) => c * ⟪ins 0 (f₁ - proj1 S f₁) (Ξ : L2 d L m),
        pairOp W f₂ (cutP S (ψ : L2 d L (m + 2)))⟫_ℂ) atTop (𝓝 0) := by
      refine squeeze_zero_norm hr ?_
      have h4 : Tendsto (fun S : Finset (Mode d) => ‖f₁ - proj1 S f₁‖) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := f₁)).sub (tendsto_proj1 f₁)
        simpa using this.norm
      have h5 := (((h4.mul_const ‖Ξ‖).const_mul (M * ‖f₂‖)).mul_const ‖ψ‖).const_mul ‖c‖
      simpa using h5
    have h6 := (((h1 f₂ (creS m f₁ Ξ) ψ).2).add (h2 f₁ Ξ (annS (m + 1) f₂ ψ)).2).add h3
    have e : -⟪creS m f₁ Ξ, annS (m + 1) f₂ (potS W (m + 2) ψ) -
          potS W (m + 1) (annS (m + 1) f₂ ψ)⟫_ℂ +
        -⟪Ξ, annS m f₁ (potS W (m + 1) (annS (m + 1) f₂ ψ)) -
          potS W m (annS m f₁ (annS (m + 1) f₂ ψ))⟫_ℂ + 0 = ⟪Ξ, commS W f₁ f₂ ψ⟫_ℂ := by
      rw [inner_creS, add_zero, ← inner_neg_right, ← inner_neg_right, ← inner_add_right, commS,
        annS_swap f₂ f₁, annS_swap f₂ f₁, map_sub, map_neg]
      congr 1
      abel
    rw [← e]
    exact h6

end NYMomentum.E

end
