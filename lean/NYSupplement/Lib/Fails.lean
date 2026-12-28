module

public import NYSupplement.Lib.Bound

/-!
# No bound without a condition on the slope of `ĥ_M`

`ĝ` is real, so `ft_nyCutoff` is an integral of nonnegative terms. If `ĥ_M = 1` up to a radius close enough to `2M`, a fixed ball of `u` with `p·u > 0` contributes a fixed amount.
-/

open MeasureTheory Filter Topology FourierTransform Metric
open scoped ENNReal InnerProductSpace Convolution SchwartzMap

public section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

theorem ft_neg {g : Space d → ℂ} (he : ∀ x, g (-x) = g x) (u : Space d) : ft g (-u) = ft g u := by
  rw [ft, ft, ← integral_neg_eq_self]
  simp only [inner_neg_neg, he]

theorem ft_im {g : Space d → ℂ} (hr : ∀ x, (g x).im = 0) (he : ∀ x, g (-x) = g x) (u : Space d) : (ft g u).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  conv_rhs => rw [← ft_neg he]
  rw [ft, ft, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal, inner_neg_left, Complex.ofReal_neg,
    Complex.conj_eq_iff_im.2 (hr x)]
  congr 2; ring

theorem exists_ft_ne_zero (hd : 1 ≤ d) {g : Space d → ℂ} (hg : IsSeed g) (h0 : g ≠ 0) : ∃ u, u ≠ 0 ∧ ft g u ≠ 0 := by
  by_contra! h
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : ft g = 0 := (continuous_ft hg).ext_on (dense_compl_singleton (0 : Space d)) continuous_const fun u hu => h u hu
  refine h0 (funext fun x => ?_)
  set S := hg.hasCompactSupport.toSchwartzMap hg.smooth
  have h2 : 𝓕 S = 0 := by
    ext w
    rw [SchwartzMap.fourier_coe]
    have := congrFun h1 ((2 * Real.pi) • w)
    rw [ft_eq_fourier, inv_smul_smul₀ two_pi_ne] at this
    exact this
  have h3 : S = 0 := by
    have h4 : 𝓕⁻ (𝓕 S : 𝓢(Space d, ℂ)) = S := fourierInv_fourier_eq S
    have h5 : 𝓕⁻ (0 : 𝓢(Space d, ℂ)) = (0 : 𝓢(Space d, ℂ)) := by
      ext x; rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]; simp
    rw [← h4, h2, h5]
  exact congrArg (fun T : 𝓢(Space d, ℂ) => T x) h3

theorem fails (hd : 1 ≤ d) {g : Space d → ℂ} (hg : IsSeed g) (hr : ∀ x, (g x).im = 0) (he : ∀ x, g (-x) = g x) (h0 : g ≠ 0) :
    ∃ c > 0, ∃ M₀ > 0, ∀ M ≥ M₀, Real.exp (-M ^ 2) < c ∧ ∃ H : Space d → ℂ, IsMomentumCutoff M H ∧
      (∀ p, (H p).im = 0 ∧ 0 ≤ (H p).re ∧ (H p).re ≤ 1) ∧ ∃ p, ‖p‖ = 2 * M ∧ c ≤ ‖ft (nyCutoff g H M) p‖ := by
  obtain ⟨u₀, hu, hgu⟩ := exists_ft_ne_zero hd hg h0
  set a := ‖u₀‖
  have ha : 0 < a := norm_pos_iff.2 hu
  have hcont : Continuous fun u => ‖ft g u‖ ^ 2 := (continuous_ft hg).norm.pow 2
  obtain ⟨S, hS⟩ := hg.exists_schwartz
  have hint : Integrable fun u => ‖ft g u‖ ^ 2 := by
    obtain ⟨A, -, hA⟩ := S.decay 0 0
    have h := (S.integrable (μ := volume)).norm.mul_const A
    refine h.mono' hcont.aestronglyMeasurable (.of_forall fun u => ?_)
    have h1 := hA u
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, hS] at h1 ⊢
    rw [Real.norm_of_nonneg (by positivity), sq]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  set B := ball u₀ (a / 2)
  have hI : 0 < ∫ u in B, ‖ft g u‖ ^ 2 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun u => by positivity) hint.integrableOn]
    refine IsOpen.measure_pos volume ((hcont.isOpen_support).inter isOpen_ball) ⟨u₀, ?_, mem_ball_self (half_pos ha)⟩
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hgu)
  set c := ((2 * Real.pi) ^ d)⁻¹ * ∫ u in B, ‖ft g u‖ ^ 2
  have hc : 0 < c := by positivity
  have ht : Tendsto (fun M : ℝ => Real.exp (-M ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hc))
  refine ⟨c, hc, max M₁ (2 * a + 1), lt_max_of_lt_right (by positivity), fun M hM => ⟨hM₁ M ((le_max_left _ _).trans hM), ?_⟩⟩
  have hMa : 2 * a < M := (lt_add_one _).trans_le ((le_max_right _ _).trans hM)
  have hM0 : 0 < M := (by positivity : 0 < 2 * a).trans hMa
  set l := (Real.exp (M ^ 2))⁻¹
  have hl : 0 < l := by positivity
  have hl1 : l ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp (sq_nonneg M))
  -- the point `p = 2M u₀ / |u₀|` and the radius up to which `ĥ_M = 1`
  set p : Space d := (2 * M / a) • u₀
  have hp : ‖p‖ = 2 * M := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; exact div_mul_cancel₀ _ ha.ne'
  set r2 := 4 * M ^ 2 - 2 * M * a * l + 4 * a ^ 2 * l ^ 2
  have hr2 : r2 < (2 * M) ^ 2 := by
    have : 2 * a * l < M := (mul_le_of_le_one_right (by positivity) hl1).trans_lt hMa
    have h2 : 0 < 2 * a * l * (M - 2 * a * l) := by have := sub_pos.2 this; positivity
    simp only [r2]; nlinarith
  set ρ := max M (Real.sqrt r2)
  have hρ : ρ < 2 * M := max_lt (by linarith) ((Real.sqrt_lt' (by positivity)).2 hr2)
  have hball : ∀ u ∈ B, ‖p - l • u‖ ≤ ρ := by
    intro u hu
    refine le_max_of_le_right (Real.le_sqrt_of_sq_le ?_)
    have hu1 : ‖u - u₀‖ < a / 2 := mem_ball_iff_norm.1 hu
    have hu2 : ‖u‖ ≤ 2 * a := by
      have := norm_le_norm_add_norm_sub u₀ u; rw [norm_sub_rev] at this
      have h' : ‖u₀‖ = a := rfl
      linarith
    have hu3 : a / 2 * a ≤ ⟪u₀, u⟫_ℝ := by
      have h1 : ⟪u₀, u⟫_ℝ = a ^ 2 + ⟪u₀, u - u₀⟫_ℝ := by rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
      have h2 := neg_le_of_abs_le (abs_real_inner_le_norm u₀ (u - u₀))
      have h3 : ‖u₀‖ * ‖u - u₀‖ ≤ a * (a / 2) := mul_le_mul_of_nonneg_left hu1.le ha.le
      nlinarith
    rw [norm_sub_sq_real, hp, inner_smul_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hl.le, RCLike.conj_to_real]
    have h4 : M * a * l ≤ 2 * M / a * (l * ⟪u₀, u⟫_ℝ) := by
      calc M * a * l = 2 * M / a * (l * (a / 2 * a)) := by field_simp
        _ ≤ _ := by gcongr
    have h5 : (l * ‖u‖) ^ 2 ≤ 4 * a ^ 2 * l ^ 2 := by
      calc (l * ‖u‖) ^ 2 ≤ (l * (2 * a)) ^ 2 := by gcongr
        _ = _ := by ring
    simp only [r2]; nlinarith
  let f : ContDiffBump (0 : Space d) := ⟨ρ, 2 * M, hM0.trans_le (le_max_left _ _), hρ⟩
  have hH : IsMomentumCutoff M fun q => ((f q : ℝ) : ℂ) :=
    { smooth := Complex.ofRealCLM.contDiff.comp f.contDiff
      one := fun q hq => by
        rw [f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hq.trans (le_max_left _ _)))]; simp
      zero := fun q hq => by rw [f.zero_of_le_dist (by simpa using hq)]; simp }
  refine ⟨_, hH, fun q => ⟨Complex.ofReal_im _, f.nonneg, f.le_one⟩, p, hp, ?_⟩
  have hsq : ∀ u, ft g u ^ 2 = ((‖ft g u‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    have h1 : ft g u = ((ft g u).re : ℂ) := (Complex.ext rfl (by simp [ft_im hr he u]))
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]; push_cast; rfl
  have hval : ft (nyCutoff g (fun q => ((f q : ℝ) : ℂ)) M) p =
      ((((2 * Real.pi) ^ d)⁻¹ * ∫ u, f (p - l • u) * ‖ft g u‖ ^ 2 : ℝ) : ℂ) := by
    rw [ft_nyCutoff hg hH, Complex.ofReal_mul, Complex.ofReal_inv, ← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [hsq]; push_cast; rfl
  have hint2 : Integrable fun u => f (p - l • u) * ‖ft g u‖ ^ 2 := by
    refine hint.bdd_mul (c := 1) (by fun_prop) (.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg f.nonneg]; exact f.le_one
  rw [hval, Complex.norm_real]
  refine le_trans ?_ (le_abs_self _)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∫ u in B, ‖ft g u‖ ^ 2 = ∫ u in B, f (p - l • u) * ‖ft g u‖ ^ 2 := by
        refine setIntegral_congr_fun measurableSet_ball fun u hu => ?_
        rw [f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hball u hu)), one_mul]
    _ ≤ _ := setIntegral_le_integral hint2 (.of_forall fun u => mul_nonneg f.nonneg (by positivity))

end NYSupplement

end
