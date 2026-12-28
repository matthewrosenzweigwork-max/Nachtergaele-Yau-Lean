module

public import NYMomentum.Lib.E.Commutator
public import NYMomentum.Lib.E.Moll

/-!
# Comparison of the mollified terms with the commutator

For a pure state of a sector, the commutator of `a(f₂) a(f₁)` with the pair potential, averaged over
the translations, differs from the sum of the mollified pair term and third-particle term by an
amount controlled by the momentum measure.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- A function in `Cc d`, boxed and translated, as a vector of `L²(Λ)`. -/
def tf (L : ℝ) [Fact (0 < L)] (f : Cc d) (y : Torus d L) : H1 d L := trn y (resLp d L (ccLp f))

/-- Translations and restrictions do not increase the norm. -/
theorem norm_tf_le (f : Cc d) (y : Torus d L) : ‖tf L f y‖ ≤ ‖ccLp f‖ :=
  (LinearIsometry.norm_map _ _).trans_le (norm_resLp_le _)

/-- The total mass of the momentum measure as a sum. -/
theorem hasSum_mass (Γ : DensityMatrix d L) [IsFiniteMeasure Γ.momentumMeasure] :
    HasSum (fun k => (L ^ d)⁻¹ * Γ.N k) (Γ.momentumMeasure.real Set.univ) := by
  have h := hasSum_momentumMeasure Γ (F := fun _ => (1 : ℝ)) (integrable_const _)
  simpa using h

/-- The deviation of the mollifier from the point mass, with a momentum cutoff. -/
theorem tendsto_cut_sum (Γ : DensityMatrix d L) [IsFiniteMeasure Γ.momentumMeasure]
    (φ : Mollifier d) (η : ℝ) :
    Tendsto (fun S : Finset (Mode d) => ∑' k : Mode d, (L ^ d)⁻¹ *
      ‖(if k ∈ S then 1 else 0) - mh φ η (momentum L k)‖ ^ 2 * Γ.N k) atTop
      (𝓝 (∫ p, ‖1 - mh φ η p‖ ^ 2 ∂Γ.momentumMeasure)) := by
  have hL : 0 < L := Fact.out
  have hb : ∀ p, ‖1 - mh φ η p‖ ^ 2 ≤ 4 := by
    intro p
    have h1 : ‖1 - mh φ η p‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have := norm_mh_le φ η p
      rw [norm_one]; linarith
    nlinarith [norm_nonneg (1 - mh φ η p)]
  have hi : Integrable (fun p => ‖1 - mh φ η p‖ ^ 2) Γ.momentumMeasure :=
    Integrable.of_bound ((continuous_const.sub (continuous_mh φ η)).norm.pow 2).aestronglyMeasurable
      4 (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (by positivity)]; exact hb p)
  rw [← (hasSum_momentumMeasure Γ hi).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => 4 * ((L ^ d)⁻¹ * Γ.N k))
    ((hasSum_mass Γ).summable.mul_left 4) (fun k => ?_) (Eventually.of_forall fun S k => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop {k}] with S hS
    rw [ite_eq_left (hS (Finset.mem_singleton_self k)), smul_eq_mul]
    ring
  · have hN := N_nonneg Γ k
    have h1 : ‖(if k ∈ S then (1 : ℂ) else 0) - mh φ η (momentum L k)‖ ^ 2 ≤ 4 := by
      split_ifs
      · exact hb _
      · rw [zero_sub, norm_neg]
        have := norm_mh_le φ η (momentum L k)
        nlinarith [norm_nonneg (mh φ η (momentum L k))]
    rw [Real.norm_of_nonneg (by positivity)]
    calc (L ^ d)⁻¹ * ‖(if k ∈ S then (1 : ℂ) else 0) - mh φ η (momentum L k)‖ ^ 2 * Γ.N k
        ≤ (L ^ d)⁻¹ * 4 * Γ.N k := by gcongr
      _ = _ := by ring

/-- The averaged quadratic form of the cut-off point mass is at most the total mass. -/
theorem avg_qf_dl_le (Γ : DensityMatrix d L) [IsFiniteMeasure Γ.momentumMeasure]
    (S : Finset (Mode d)) (z : Torus d L) :
    ∫ y, qf Γ (ah y (dl S z)) ∂nvol d L ≤ Γ.momentumMeasure.real Set.univ := by
  have hL : 0 < L := Fact.out
  refine hasSum_le (fun k => ?_) (hasSum_avg_qf Γ (dl S z)) (hasSum_mass Γ)
  refine mul_le_mul_of_nonneg_right ?_ (N_nonneg Γ k)
  rw [inner_pw_dl]
  split_ifs
  · rw [RCLike.norm_conj, planeWave1_eq_chr, norm_mul, norm_chr, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, sq, sq_normalization]
  · rw [norm_zero, zero_pow two_ne_zero]; positivity

/-- The averaged quadratic form of the mollified field is at most the total mass. -/
theorem avg_qf_hη_le (Γ : DensityMatrix d L) [IsFiniteMeasure Γ.momentumMeasure]
    (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (z : Space d)
    (hs : Function.support (φ.at η z).1 ⊆ cube d L) :
    ∫ y, qf Γ (ah y (hη L φ η z)) ∂nvol d L ≤ Γ.momentumMeasure.real Set.univ := by
  have hL : 0 < L := Fact.out
  refine hasSum_le (fun k => ?_) (hasSum_avg_qf Γ (hη L φ η z)) (hasSum_mass Γ)
  refine mul_le_mul_of_nonneg_right ?_ (N_nonneg Γ k)
  have h := inner_pw_diff (L := L) ∅ φ η z hs k
  have h0 : dl (∅ : Finset (Mode d)) (cl L z) = 0 := by simp [dl]
  rw [h0, zero_sub, inner_neg_right, norm_neg] at h
  rw [h]
  have h1 := norm_mh_le φ η (momentum L k)
  have h2 : ‖(if k ∈ (∅ : Finset (Mode d)) then (1 : ℂ) else 0) - mh φ η (momentum L k)‖ ^ 2 ≤ 1 := by
    simp only [Finset.notMem_empty, ite_false, zero_sub, norm_neg]
    exact pow_le_one₀ (norm_nonneg _) h1
  have h3 : 0 ≤ (L ^ d)⁻¹ := by positivity
  nlinarith

/-- The averaged quadratic form of the difference. -/
theorem avg_qf_diff (Γ : DensityMatrix d L) (S : Finset (Mode d))
    (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (z : Space d)
    (hs : Function.support (φ.at η z).1 ⊆ cube d L) :
    ∫ y, qf Γ (ah y (dl S (cl L z) - hη L φ η z)) ∂nvol d L = ∑' k : Mode d, (L ^ d)⁻¹ *
      ‖(if k ∈ S then 1 else 0) - mh φ η (momentum L k)‖ ^ 2 * Γ.N k := by
  rw [← (hasSum_avg_qf Γ (dl S (cl L z) - hη L φ η z)).tsum_eq]
  exact tsum_congr fun k => by rw [inner_pw_diff S φ η z hs k]

/-- **The comparison at one position**, averaged over the translations. -/
theorem norm_avg_sub_le (Γ : DensityMatrix d L) [IsFiniteMeasure Γ.momentumMeasure]
    (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (f₁ f₂ g₁ g₂ : Cc d) {C : ℝ}
    (z : Space d) (hs : Function.support (φ.at η z).1 ⊆ cube d L)
    (hC : ∀ y : Torus d L, ‖GG L g₁ g₂ y‖ ≤ C ∧ ‖Mp L W f₁ f₂ z y‖ ≤ C ∧ ‖Mt L W f₁ f₂ z y‖ ≤ C)
    (S : Finset (Mode d)) {δ : ℝ} (hδ : 0 < δ) :
    ‖(∫ y, st Γ (opPT L W f₁ f₂ g₁ g₂ z y (dl S (cl L z))) ∂nvol d L) -
        ∫ y, st Γ (opPT L W f₁ f₂ g₁ g₂ z y (hη L φ η z)) ∂nvol d L‖ ≤
      ((C * C) ^ 2 + 2) * (δ + δ * (2 * Γ.momentumMeasure.real Set.univ) + δ⁻¹ *
        ∑' k : Mode d, (L ^ d)⁻¹ *
          ‖(if k ∈ S then 1 else 0) - mh φ η (momentum L k)‖ ^ 2 * Γ.N k) := by
  have c : ∀ h : H1 d L, Continuous fun y : Torus d L => opPT L W f₁ f₂ g₁ g₂ z y h := fun h =>
    continuous_opPT W f₁ f₂ g₁ g₂ continuous_const continuous_id continuous_const
  have i1 := integrable_qf Γ (dl S (cl L z))
  have i2 := integrable_qf Γ (hη L φ η z)
  have i3 := integrable_qf Γ (dl S (cl L z) - hη L φ η z)
  rw [← integral_sub (integrable_st Γ (c _)) (integrable_st Γ (c _))]
  refine (norm_integral_le_of_norm_le (g := fun y => ((C * C) ^ 2 + 2) * (δ + δ *
    (qf Γ (ah y (dl S (cl L z))) + qf Γ (ah y (hη L φ η z))) +
      δ⁻¹ * qf Γ (ah y (dl S (cl L z) - hη L φ η z))))
    ((((integrable_const δ).add ((i1.add i2).const_mul δ)).add (i3.const_mul δ⁻¹)).const_mul _)
    (ae_of_all _ fun y => norm_st_opPT_sub_le Γ W f₁ f₂ g₁ g₂ z y (hC y) _ _ hδ)).trans ?_
  have e : ∫ y, ((C * C) ^ 2 + 2) * (δ + δ *
      (qf Γ (ah y (dl S (cl L z))) + qf Γ (ah y (hη L φ η z))) +
        δ⁻¹ * qf Γ (ah y (dl S (cl L z) - hη L φ η z))) ∂nvol d L =
      ((C * C) ^ 2 + 2) * (δ + δ * ((∫ y, qf Γ (ah y (dl S (cl L z))) ∂nvol d L) +
        ∫ y, qf Γ (ah y (hη L φ η z)) ∂nvol d L) +
        δ⁻¹ * ∫ y, qf Γ (ah y (dl S (cl L z) - hη L φ η z)) ∂nvol d L) := by
    rw [integral_const_mul, integral_add (by exact (integrable_const δ).add ((i1.add i2).const_mul δ))
      (i3.const_mul δ⁻¹), integral_add (integrable_const δ) (by exact (i1.add i2).const_mul δ),
      integral_const_mul, integral_const_mul, integral_add i1 i2]
    simp
  rw [e, avg_qf_diff Γ S φ η z hs]
  have h1 := avg_qf_dl_le Γ S (cl L z)
  have h2 := avg_qf_hη_le Γ φ η z hs
  gcongr
  linarith

end NYMomentum.E

end
