module

public import NYMomentum.Lib.E.Compare

/-!
# The comparison for pure states

The momentum cutoff is removed for a vector of a sector: the commutator with the pair potential,
averaged over the translations, is close to the mollified terms.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ} {m : ℕ}

/-- The averaged expectation of the commutator with the pair potential. -/
def commAvg (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (ψ : sector d L (m + 2)) : ℂ :=
  ∫ y, ⟪annS m (tf L g₂ y) (annS (m + 1) (tf L g₁ y) ψ),
    commS W (tf L f₁ y) (tf L f₂ y) ψ⟫_ℂ ∂nvol d L

/-- The cut-off integral at the translation `y`. -/
def eS (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (r : ℝ) (Ψ : Fock d L) (S : Finset (Mode d))
    (y : Torus d L) : ℂ :=
  ∫ z in Metric.closedBall (0 : Space d) r, ⟪Ψ, opPT L W f₁ f₂ g₁ g₂ z y (dl S (cl L z)) Ψ⟫_ℂ

/-- The integrand of `eS` is jointly continuous. -/
theorem continuous_eS_integrand (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (Ψ : Fock d L)
    (S : Finset (Mode d)) : Continuous fun p : Torus d L × Space d =>
      ⟪Ψ, opPT L W f₁ f₂ g₁ g₂ p.2 p.1 (dl S (cl L p.2)) Ψ⟫_ℂ :=
  continuous_const.inner ((continuous_opPT W f₁ f₂ g₁ g₂ continuous_snd continuous_fst
    ((continuous_dl S).comp (continuous_cl.comp continuous_snd))).clm_apply continuous_const)

/-- `eS` is continuous in the translation. -/
theorem continuous_eS (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (r : ℝ) (Ψ : Fock d L)
    (S : Finset (Mode d)) : Continuous (eS W f₁ f₂ g₁ g₂ r Ψ S) :=
  continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (y : Torus d L) (z : Space d) =>
      ⟪Ψ, opPT L W f₁ f₂ g₁ g₂ z y (dl S (cl L z)) Ψ⟫_ℂ)
    (continuous_eS_integrand W f₁ f₂ g₁ g₂ Ψ S) (isCompact_closedBall _ _)

/-- Exchange of the integrals over positions and translations. -/
theorem integral_eS (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (r : ℝ) (Ψ : Fock d L)
    (S : Finset (Mode d)) :
    ∫ y, eS W f₁ f₂ g₁ g₂ r Ψ S y ∂nvol d L = ∫ z in Metric.closedBall (0 : Space d) r,
      ∫ y, ⟪Ψ, opPT L W f₁ f₂ g₁ g₂ z y (dl S (cl L z)) Ψ⟫_ℂ ∂nvol d L := by
  have hc := continuous_eS_integrand (L := L) W f₁ f₂ g₁ g₂ Ψ S
  have hK : IsCompact ((Set.univ : Set (Torus d L)) ×ˢ Metric.closedBall (0 : Space d) r) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hi : Integrable (Function.uncurry fun (y : Torus d L) (z : Space d) =>
      ⟪Ψ, opPT L W f₁ f₂ g₁ g₂ z y (dl S (cl L z)) Ψ⟫_ℂ)
      ((nvol d L).prod (volume.restrict (Metric.closedBall (0 : Space d) r))) := by
    have h1 : ((nvol d L).prod (volume.restrict (Metric.closedBall (0 : Space d) r))) =
        ((nvol d L).prod volume).restrict
          ((Set.univ : Set (Torus d L)) ×ˢ Metric.closedBall (0 : Space d) r) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [h1]
    exact (hc.continuousOn (s := _)).integrableOn_compact hK
  exact integral_integral_swap hi

/-- The averages of the cut-off integrals converge to the averaged commutator. -/
theorem tendsto_integral_eS (W : Interaction d R) {f₁ f₂ : Cc d} (g₁ g₂ : Cc d) {r : ℝ}
    (hL : 2 * r < L) (hf : ∀ x, r - |R| ≤ ‖x‖ → f₁.1 x = 0 ∧ f₂.1 x = 0)
    (hz : ∀ z : Space d, r ≤ ‖z‖ → f₁.1 z = 0 ∧ (W.mulAt z f₁).1 = 0 ∧ (W.mulAt z f₂).1 = 0)
    (ψ : sector d L (m + 2)) :
    Tendsto (fun S : Finset (Mode d) =>
      ∫ y, eS W f₁ f₂ g₁ g₂ r (lp.single 2 (m + 2) ψ : Fock d L) S y ∂nvol d L) atTop
      (𝓝 (commAvg W f₁ f₂ g₁ g₂ ψ)) := by
  obtain ⟨C, hC0, hC⟩ := tendsto_comm (L := L) W m
  have hG : ∀ y : Torus d L, GG L g₁ g₂ y (lp.single 2 (m + 2) ψ : Fock d L) =
      lp.single 2 m (annS m (tf L g₂ y) (annS (m + 1) (tf L g₁ y) ψ)) := by
    intro y
    rw [GG, ContinuousLinearMap.comp_apply, fld, fld, annihilation_single_succ,
      annihilation_single_succ]
    rfl
  have he : ∀ (S : Finset (Mode d)) (y : Torus d L),
      eS W f₁ f₂ g₁ g₂ r (lp.single 2 (m + 2) ψ : Fock d L) S y =
      ∫ z, (pairI W S (tf L f₁ y) (tf L f₂ y)
          (lp.single 2 m (annS m (tf L g₂ y) (annS (m + 1) (tf L g₁ y) ψ)))
          (lp.single 2 (m + 2) ψ) z +
        thirdI W S (tf L f₁ y) (tf L f₂ y)
          (lp.single 2 m (annS m (tf L g₂ y) (annS (m + 1) (tf L g₁ y) ψ)))
          (lp.single 2 (m + 2) ψ) z) := by
    intro S y
    rw [eS, ← integral_torus_eq W g₁ g₂ hL hf hz S y, hG]
    rfl
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => C * ‖ccLp f₁‖ * ‖ccLp f₂‖ * (‖ccLp g₂‖ * (‖ccLp g₁‖ * ‖ψ‖)) * ‖ψ‖)
    (Eventually.of_forall fun S => (continuous_eS W f₁ f₂ g₁ g₂ r _ S).aestronglyMeasurable)
    (Eventually.of_forall fun S => ae_of_all _ fun y => ?_) (integrable_const _)
    (ae_of_all _ fun y => ?_)
  · rw [he]
    refine ((hC _ _ _ ψ).1 S).trans ?_
    have h1 : ‖annS m (tf L g₂ y) (annS (m + 1) (tf L g₁ y) ψ)‖ ≤
        ‖ccLp g₂‖ * (‖ccLp g₁‖ * ‖ψ‖) := by
      refine (norm_annS_le _ _).trans ?_
      gcongr
      · exact norm_tf_le g₂ y
      · refine (norm_annS_le _ _).trans ?_
        gcongr
        exact norm_tf_le g₁ y
    gcongr
    · exact norm_tf_le f₁ y
    · exact norm_tf_le f₂ y
  · simp_rw [he]
    exact (hC _ _ _ ψ).2

/-- **The comparison for pure states.** -/
theorem compare_pure (W : Interaction d R) (φ : Mollifier d) (f₁ f₂ g₁ g₂ : Cc d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : {η : ℝ // 0 < η}, ∃ L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], L₀ < L →
      ∀ (m : ℕ) (ψ : sector d L (m + 2)) (Γ : DensityMatrix d L) [IsFiniteMeasure Γ.momentumMeasure],
      (∀ X : Op d L, st Γ X = ⟪(lp.single 2 (m + 2) ψ : Fock d L),
        X (lp.single 2 (m + 2) ψ)⟫_ℂ) → ∀ δ : ℝ, 0 < δ →
      ‖commAvg W f₁ f₂ g₁ g₂ ψ - (pairTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂ +
          thirdTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂)‖ ≤
        C * (δ + δ * (2 * Γ.momentumMeasure.real Set.univ) +
          δ⁻¹ * ∫ p, ‖1 - mh φ η p‖ ^ 2 ∂Γ.momentumMeasure) := by
  obtain ⟨r, hr, hrR, hf, hz⟩ := exists_radius W f₁ f₂
  obtain ⟨C, hC0, hC⟩ := exists_bound_factors W f₁ f₂ g₁ g₂
  obtain ⟨ρ, hρ⟩ := φ.compact.isCompact.isBounded.subset_closedBall (0 : Space d)
  set v := (volume : Measure (Space d)).real (Metric.closedBall (0 : Space d) r)
  refine ⟨((C * C) ^ 2 + 2) * v, by positivity, fun η => ⟨2 * (r + η.1 * |ρ| + 1),
    fun L _ hL m ψ Γ _ hΓ δ hδ => ?_⟩⟩
  have hη := η.2
  have hL2 : 2 * r < L := by
    have : 0 ≤ η.1 * |ρ| := by positivity
    linarith
  have hs : ∀ z ∈ Metric.closedBall (0 : Space d) r,
      Function.support (φ.at η z).1 ⊆ cube d L := by
    intro z hz' x hx
    refine mem_cube_of_norm_lt ?_
    rw [mem_closedBall_zero_iff] at hz'
    have h1 : φ.toFun (η.1⁻¹ • (x - z)) ≠ 0 := by
      intro h
      refine hx ?_
      change (((η.1 ^ d)⁻¹ * φ.toFun (η.1⁻¹ • (x - z)) : ℝ) : ℂ) = 0
      rw [h, mul_zero, Complex.ofReal_zero]
    have h2 := hρ (subset_tsupport _ h1)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hη.le,
      inv_mul_le_iff₀ hη] at h2
    have h3 : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
      simpa using norm_add_le (x - z) z
    have h4 : η.1 * ρ ≤ η.1 * |ρ| := by gcongr; exact le_abs_self ρ
    linarith
  set Ψ : Fock d L := lp.single 2 (m + 2) ψ
  have key : ∀ S : Finset (Mode d),
      ‖(∫ y, eS W f₁ f₂ g₁ g₂ r Ψ S y ∂nvol d L) - (pairTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂ +
          thirdTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂)‖ ≤
        ((C * C) ^ 2 + 2) * (δ + δ * (2 * Γ.momentumMeasure.real Set.univ) + δ⁻¹ *
        ∑' k : Mode d, (L ^ d)⁻¹ *
          ‖(if k ∈ S then 1 else 0) - mh φ η (momentum L k)‖ ^ 2 * Γ.N k) * v := by
    intro S
    rw [integral_eS, pair_add_third Γ W φ η g₁ g₂ hz]
    simp_rw [← hΓ]
    have hcpt := isCompact_closedBall (0 : Space d) r
    have c1 : Continuous fun z : Space d =>
        ∫ y, st Γ (opPT L W f₁ f₂ g₁ g₂ z y (dl S (cl L z))) ∂nvol d L :=
      continuous_avg Γ (X := fun z y => opPT L W f₁ f₂ g₁ g₂ z y (dl S (cl L z)))
        (continuous_opPT W f₁ f₂ g₁ g₂ continuous_fst continuous_snd
          ((continuous_dl S).comp (continuous_cl.comp continuous_fst)))
    have c2 := continuous_avg_opPT Γ W φ η f₁ f₂ g₁ g₂
    rw [← integral_sub (c1.continuousOn.integrableOn_compact hcpt)
      (c2.continuousOn.integrableOn_compact hcpt)]
    exact norm_setIntegral_le_of_norm_le_const hcpt.measure_lt_top fun z hz' =>
      norm_avg_sub_le Γ W φ η f₁ f₂ g₁ g₂ z (hs z hz') (fun y => hC L z y) S hδ
  have h1 := ((tendsto_integral_eS W g₁ g₂ hL2 hf hz ψ).sub_const
    (pairTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂ + thirdTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂)).norm
  have h2 := (((((tendsto_cut_sum Γ φ η).const_mul δ⁻¹).const_add
    (δ + δ * (2 * Γ.momentumMeasure.real Set.univ))).const_mul ((C * C) ^ 2 + 2)).mul_const v)
  refine (le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall key)).trans (le_of_eq ?_)
  ring

end NYMomentum.E

end
