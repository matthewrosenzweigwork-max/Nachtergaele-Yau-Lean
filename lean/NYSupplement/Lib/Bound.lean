module

public import NYSupplement.Lib.Fourier

/-!
# The bound for `|p| ≥ 2M`

`ĥ_M(p) = 0`, so `|ĥ_M(p - u/λ)| ≤ K |u| / λ` in `ft_nyCutoff`.
-/

open MeasureTheory Filter Topology FourierTransform
open scoped ENNReal InnerProductSpace Convolution SchwartzMap

public section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

theorem IsSeed.exists_schwartz {g : Space d → ℂ} (hg : IsSeed g) : ∃ S : 𝓢(Space d, ℂ), ∀ u, S u = ft g u :=
  NYSupplement.exists_schwartz hg.hasCompactSupport hg.smooth

theorem continuous_ft {g : Space d → ℂ} (hg : IsSeed g) : Continuous (ft g) := by
  obtain ⟨S, hS⟩ := hg.exists_schwartz
  exact (funext hS : (S : Space d → ℂ) = ft g) ▸ S.continuous

theorem decay {g : Space d → ℂ} (hg : IsSeed g) : ∃ C : ℝ, ∀ p, ‖ft g p‖ ≤ C * ((1 + ‖p‖ ^ 2) ^ 3)⁻¹ := by
  obtain ⟨S, hS⟩ := hg.exists_schwartz
  obtain ⟨A, -, hA⟩ := S.decay 0 0
  obtain ⟨B, -, hB⟩ := S.decay 6 0
  refine ⟨4 * (A + B), fun p => ?_⟩
  have h1 := hA p; have h2 := hB p
  simp only [norm_iteratedFDeriv_zero, hS, pow_zero, one_mul] at h1 h2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h3 : (1 + ‖p‖ ^ 2) ^ 3 ≤ 4 * (1 + ‖p‖ ^ 6) := by
    nlinarith [mul_nonneg (add_nonneg zero_le_one (sq_nonneg ‖p‖)) (sq_nonneg (1 - ‖p‖ ^ 2))]
  nlinarith [mul_le_mul_of_nonneg_left h3 (norm_nonneg (ft g p))]

theorem moment_integrable {g : Space d → ℂ} (hg : IsSeed g) : Integrable fun u => ‖u‖ * ‖ft g u‖ ^ 2 := by
  obtain ⟨S, hS⟩ := hg.exists_schwartz
  obtain ⟨A, -, hA⟩ := S.decay 0 0
  have h := (S.integrable_pow_mul volume 1).mul_const A
  refine h.mono' ((continuous_norm.mul ((continuous_ft hg).norm.pow 2)).aestronglyMeasurable) (.of_forall fun u => ?_)
  have h1 := hA u
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, hS] at h1 ⊢
  rw [Real.norm_of_nonneg (by positivity), pow_one, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem bound {g : Space d → ℂ} (hg : IsSeed g) {M : ℝ} {H : Space d → ℂ} (hH : IsMomentumCutoff M H)
    {K : NNReal} (hK : LipschitzWith K H) {p : Space d} (hp : 2 * M ≤ ‖p‖) :
    ‖ft (nyCutoff g H M) p‖ ≤ K * seedMoment g * Real.exp (-M ^ 2) := by
  have h1 : ∀ u, ‖H (p - (Real.exp (M ^ 2))⁻¹ • u) * ft g u ^ 2‖ ≤ K * Real.exp (-M ^ 2) * (‖u‖ * ‖ft g u‖ ^ 2) := by
    intro u
    have h := hK.norm_sub_le (p - (Real.exp (M ^ 2))⁻¹ • u) p
    rw [hH.zero p hp, sub_zero, sub_sub_cancel_left, norm_neg, norm_smul, ← Real.exp_neg, Real.norm_of_nonneg (Real.exp_pos _).le] at h
    replace h : ‖H (p - (Real.exp (M ^ 2))⁻¹ • u)‖ ≤ K * (Real.exp (-M ^ 2) * ‖u‖) := by simpa only [Real.exp_neg] using h
    rw [norm_mul, norm_pow]
    calc _ ≤ K * (Real.exp (-M ^ 2) * ‖u‖) * ‖ft g u‖ ^ 2 := by gcongr
      _ = _ := by ring
  rw [ft_nyCutoff hg hH, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ u, K * Real.exp (-M ^ 2) * (‖u‖ * ‖ft g u‖ ^ 2) := by
        gcongr
        exact norm_integral_le_of_norm_le ((moment_integrable hg).const_mul _) (.of_forall h1)
    _ = _ := by rw [integral_const_mul, seedMoment]; ring

theorem isMomentumCutoff_scaled {χ : Space d → ℂ} (hχ : IsMomentumCutoff 1 χ) {M : ℝ} (hM : 0 < M) :
    IsMomentumCutoff M (scaled χ M) where
  smooth := hχ.smooth.comp (contDiff_const_smul _)
  one p hp := hχ.one _ (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM.le), inv_mul_le_iff₀ hM]; simpa using hp)
  zero p hp := hχ.zero _ (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM.le), le_inv_mul_iff₀ hM]; linarith)

theorem lipschitz_scaled {χ : Space d → ℂ} {K : NNReal} (hK : LipschitzWith K χ) {M : ℝ} (hM : 0 < M) :
    LipschitzWith (K * ⟨M⁻¹, inv_nonneg.2 hM.le⟩) (scaled χ M) := by
  refine hK.comp (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hM.le)]
  exact le_rfl

theorem bound_scaled {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ)
    {K : NNReal} (hK : LipschitzWith K χ) {M : ℝ} (hM : 0 < M) (hKM : K * seedMoment g ≤ M) {p : Space d} (hp : 2 * M ≤ ‖p‖) :
    ‖ft (nyCutoff g (scaled χ M) M) p‖ ≤ Real.exp (-M ^ 2) := by
  refine (bound hg (isMomentumCutoff_scaled hχ hM) (lipschitz_scaled hK hM) hp).trans ?_
  refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
  change (K : ℝ) * M⁻¹ * seedMoment g ≤ 1
  rw [mul_right_comm, ← div_eq_mul_inv, div_le_one hM]
  exact hKM

theorem bound_eventually {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) :
    ∃ M₀ > 0, ∀ M ≥ M₀, IsMomentumCutoff M (scaled χ M) ∧
      ∀ p, 2 * M ≤ ‖p‖ → ‖ft (nyCutoff g (scaled χ M) M) p‖ ≤ Real.exp (-M ^ 2) := by
  obtain ⟨K, hK⟩ := hχ.smooth.lipschitzWith_of_hasCompactSupport hχ.hasCompactSupport (by simp)
  refine ⟨max 1 (K * seedMoment g), lt_max_of_lt_left one_pos, fun M hM => ?_⟩
  have h0 : 0 < M := one_pos.trans_le ((le_max_left _ _).trans hM)
  exact ⟨isMomentumCutoff_scaled hχ h0, fun p hp => bound_scaled hg hχ hK h0 ((le_max_right _ _).trans hM) hp⟩

end NYSupplement

end
