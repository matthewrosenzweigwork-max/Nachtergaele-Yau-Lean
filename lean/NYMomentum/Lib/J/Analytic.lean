module

public import NYMomentum.Defs.Space
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A compactly supported function with exponentially decaying Fourier transform vanishes

The inverse Fourier integral of the transform is analytic along every line through the origin and
agrees with the function almost everywhere.
-/

open MeasureTheory Filter Topology
open scoped FourierTransform SchwartzMap ContDiff InnerProductSpace

public section

namespace NYMomentum.J

variable {d : ℕ}

/-- An integrable function with integrable Fourier transform is a.e. the inverse Fourier integral
of its transform. -/
theorem ae_eq_fourierInv_fourier {g : Space d → ℂ} (hg : Integrable g) (hF : Integrable (𝓕 g)) :
    Continuous (𝓕⁻ (𝓕 g)) ∧ g =ᵐ[volume] 𝓕⁻ (𝓕 g) := by
  set F : Space d → ℂ := 𝓕 g with hFdef
  have hcont : Continuous (𝓕⁻ F) := by
    have h : 𝓕⁻ F = fun x => 𝓕 F (-x) := funext fun x => Real.fourierInv_eq_fourier_neg F x
    rw [h]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hF).comp continuous_neg
  refine ⟨hcont, ae_eq_of_integral_contDiff_smul_eq hg.locallyIntegrable
    hcont.locallyIntegrable fun h hh hhs => ?_⟩
  have hs : HasCompactSupport fun x => (h x : ℂ) := hhs.comp_left Complex.ofReal_zero
  have hc : ContDiff ℝ ∞ fun x => (h x : ℂ) := (Complex.ofRealCLM.contDiff (n := ∞)).comp hh
  set H : 𝓢(Space d, ℂ) := hs.toSchwartzMap hc with hH
  set K : 𝓢(Space d, ℂ) := 𝓕⁻ H with hK
  have hKH : 𝓕 (K : Space d → ℂ) = (H : Space d → ℂ) := by
    have e : 𝓕 K = H := by rw [hK]; exact FourierTransform.fourier_fourierInv_eq H
    rw [← SchwartzMap.fourier_coe, e]
  have h1 : ∫ q, F q * K q = ∫ x, g x * H x := by
    have e : ∫ q, F q • K q = ∫ x, g x • 𝓕 (K : Space d → ℂ) x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space d))
        Real.continuous_fourierChar continuous_inner hg K.integrable
    simp only [smul_eq_mul] at e
    rw [hKH] at e
    exact e
  have h2 : ∫ x, 𝓕⁻ F x * H x = ∫ q, F q * K q := by
    have hHn : Integrable fun x => H (-x) := H.integrable.comp_neg
    have e : ∫ q, 𝓕 F q • H (-q) = ∫ x, F x • 𝓕 (fun x => H (-x)) x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space d))
        Real.continuous_fourierChar continuous_inner hF hHn
    simp only [smul_eq_mul] at e
    have eK : ∀ q, 𝓕 (fun x => H (-x)) q = K q := by
      intro q
      rw [hK, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_comp_neg]
    simp only [eK] at e
    rw [← e, ← integral_neg_eq_self (fun x => 𝓕⁻ F x * H x)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change 𝓕⁻ F (-x) * H (-x) = 𝓕 F x * H (-x)
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  have h3 : ∀ u : Space d → ℂ, ∫ x, h x • u x = ∫ x, u x * H x := fun u =>
    integral_congr_ae (ae_of_all _ fun x => by
      change h x • u x = u x * (h x : ℂ)
      rw [Complex.real_smul, mul_comm])
  rw [h3, h3, h2, h1]

/-- The inverse Fourier integral of an exponentially decaying function vanishes identically if it
vanishes far from the origin. -/
theorem fourierInv_eq_zero {F : Space d → ℂ} (hF : Continuous F) {c : ℝ} (hc : 0 < c)
    (hi : Integrable fun q => Real.exp (c * ‖q‖) * ‖F q‖) {ρ : ℝ}
    (h0 : ∀ x : Space d, ρ < ‖x‖ → 𝓕⁻ F x = 0) {v : Space d} (hv : ‖v‖ = 1) (t : ℝ) :
    𝓕⁻ F (t • v) = 0 := by
  set k : Space d → ℂ := fun q => 2 * Real.pi * Complex.I * (⟪q, v⟫_ℝ : ℂ) with hk
  set Φ : ℂ → Space d → ℂ := fun z q => Complex.exp (z * k q) * F q with hΦ
  set H : ℂ → ℂ := fun z => ∫ q, Φ z q with hH
  set r : ℝ := c / (4 * Real.pi) with hr
  set U : Set ℂ := Complex.im ⁻¹' Set.Ioo (-r) r with hU
  have hr0 : 0 < r := by
    have := Real.pi_pos
    positivity
  have hUo : IsOpen U := isOpen_Ioo.preimage Complex.continuous_im
  have hUc : IsPreconnected U := ((convex_Ioo (-r) r).linear_preimage Complex.imLm).isPreconnected
  have hkc : Continuous k := continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))
  have hΦc : ∀ z, Continuous (Φ z) := fun z =>
    (Complex.continuous_exp.comp (continuous_const.mul hkc)).mul hF
  have hin : ∀ q : Space d, |⟪q, v⟫_ℝ| ≤ ‖q‖ := fun q => by
    simpa [hv] using abs_real_inner_le_norm q v
  have hkn : ∀ q, ‖k q‖ ≤ 2 * Real.pi * ‖q‖ := by
    intro q
    simp only [hk, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, RCLike.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left (hin q) (by positivity)
  have hexp : ∀ z ∈ U, ∀ q, ‖Complex.exp (z * k q)‖ ≤ Real.exp (c / 2 * ‖q‖) := by
    intro z hz q
    have e : (z * k q).re = -(z.im * (2 * Real.pi * ⟪q, v⟫_ℝ)) := by
      simp [hk, Complex.mul_re, Complex.mul_im]
    rw [Complex.norm_exp, e, Real.exp_le_exp]
    have h1 : |z.im| ≤ r := (abs_lt.2 hz).le
    have h2 : |z.im * (2 * Real.pi * ⟪q, v⟫_ℝ)| ≤ r * (2 * Real.pi * ‖q‖) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left (hin q) (by positivity)) (by positivity)
        hr0.le
    have h3 : r * (2 * Real.pi * ‖q‖) = c / 2 * ‖q‖ := by
      rw [hr]
      field_simp
      ring
    linarith [neg_le_abs (z.im * (2 * Real.pi * ⟪q, v⟫_ℝ))]
  have hΦi : ∀ z ∈ U, Integrable (Φ z) := by
    intro z hz
    refine hi.mono' (hΦc z).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [hΦ, norm_mul]
    refine mul_le_mul_of_nonneg_right ((hexp z hz q).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hdiff : DifferentiableOn ℂ H U := by
    intro z₀ hz₀
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := Φ)
      (F' := fun z q => k q * Φ z q) (x₀ := z₀) (s := U)
      (bound := fun q => 4 * Real.pi / c * (Real.exp (c * ‖q‖) * ‖F q‖))
      (hUo.mem_nhds hz₀) (Eventually.of_forall fun z => (hΦc z).aestronglyMeasurable)
      (hΦi z₀ hz₀) (hkc.mul (hΦc z₀)).aestronglyMeasurable
      (ae_of_all _ fun q z hz => ?_) (hi.const_mul _) (ae_of_all _ fun q z _ => ?_)
    · exact h.2.differentiableAt.differentiableWithinAt
    · have h1 : ‖q‖ ≤ 2 / c * Real.exp (c / 2 * ‖q‖) := by
        have h := Real.add_one_le_exp (c / 2 * ‖q‖)
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        linarith
      have h2 : ‖k q‖ ≤ 4 * Real.pi / c * Real.exp (c / 2 * ‖q‖) := by
        refine (hkn q).trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_)
        ring
      have h3 : Real.exp (c * ‖q‖) = Real.exp (c / 2 * ‖q‖) * Real.exp (c / 2 * ‖q‖) := by
        rw [← Real.exp_add]
        congr 1
        ring
      change ‖k q * (Complex.exp (z * k q) * F q)‖ ≤ _
      rw [norm_mul (k q), norm_mul (Complex.exp (z * k q)), h3]
      calc ‖k q‖ * (‖Complex.exp (z * k q)‖ * ‖F q‖)
          ≤ (4 * Real.pi / c * Real.exp (c / 2 * ‖q‖)) * (Real.exp (c / 2 * ‖q‖) * ‖F q‖) :=
            mul_le_mul h2 (mul_le_mul_of_nonneg_right (hexp z hz q) (norm_nonneg _))
              (by positivity) (by positivity)
        _ = _ := by ring
    · have h1 : HasDerivAt (fun z : ℂ => z * k q) (k q) z := by
        simpa using (hasDerivAt_id z).mul_const (k q)
      have h2 := h1.cexp.mul_const (F q)
      exact h2.congr_deriv (by simp only [hΦ]; ring)
  have hreal : ∀ s : ℝ, H s = 𝓕⁻ F (s • v) := by
    intro s
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    change Complex.exp ((s : ℂ) * k q) * F q =
      Complex.exp (((2 * Real.pi * ⟪q, s • v⟫_ℝ : ℝ) : ℂ) * Complex.I) * F q
    congr 2
    rw [inner_smul_right]
    simp only [hk]
    push_cast
    ring
  have hmem : ∀ s : ℝ, (s : ℂ) ∈ U := fun s => by
    change (s : ℂ).im ∈ Set.Ioo (-r) r
    rw [Complex.ofReal_im]
    exact ⟨neg_neg_of_pos hr0, hr0⟩
  set s₀ : ℝ := max ρ 0 + 1 with hs₀
  have hzero : ∀ᶠ s : ℝ in 𝓝[≠] s₀, H s = 0 := by
    have h1 : ∀ᶠ s : ℝ in 𝓝 s₀, max ρ 0 < s := eventually_gt_nhds (lt_add_one _)
    filter_upwards [nhdsWithin_le_nhds h1] with s hs
    rw [hreal]
    refine h0 _ ?_
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ((le_max_right ρ 0).trans hs.le)]
    exact (le_max_left ρ 0).trans_lt hs
  have hfreq : ∃ᶠ z in 𝓝[≠] (s₀ : ℂ), H z = 0 := by
    have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] s₀) (𝓝[≠] (s₀ : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun s hs h =>
        hs (Complex.ofReal_injective h)
    exact ht.frequently hzero.frequently
  have h := (hdiff.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_frequently_eq_zero hUc
    (hmem s₀) hfreq
  rw [← hreal]
  exact h (hmem t)

/-- A compactly supported integrable function with exponentially decaying Fourier transform
vanishes almost everywhere. -/
theorem ae_eq_zero_of_fourier_exp_decay (hd : 1 ≤ d) {g : Space d → ℂ} (hg : Integrable g)
    {ρ : ℝ} (hs : ∀ᵐ x, ρ < ‖x‖ → g x = 0) {c : ℝ} (hc : 0 < c)
    (hi : Integrable fun q => Real.exp (c * ‖q‖) * ‖𝓕 g q‖) : g =ᵐ[volume] 0 := by
  have hFc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (by exact continuous_inner) hg
  have hF : Integrable (𝓕 g) := by
    refine hi.mono' hFc.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
    positivity
  obtain ⟨hcont, hae⟩ := ae_eq_fourierInv_fourier hg hF
  have h0 : ∀ x : Space d, ρ < ‖x‖ → 𝓕⁻ (𝓕 g) x = 0 := by
    have hUo : IsOpen {x : Space d | ρ < ‖x‖} := isOpen_lt continuous_const continuous_norm
    have h : 𝓕⁻ (𝓕 g) =ᵐ[volume.restrict {x : Space d | ρ < ‖x‖}] 0 := by
      refine (ae_restrict_iff' hUo.measurableSet).2 ?_
      filter_upwards [hae, hs] with x h1 h2 hx
      rw [← h1]
      exact h2 hx
    exact fun x hx => Measure.eqOn_open_of_ae_eq h hUo hcont.continuousOn continuousOn_const hx
  have hzero : ∀ x, 𝓕⁻ (𝓕 g) x = 0 := by
    intro x
    by_cases hx : x = 0
    · have h := fourierInv_eq_zero hFc hc hi h0 (v := EuclideanSpace.single ⟨0, hd⟩ 1)
        (by simp) 0
      rwa [zero_smul, ← hx] at h
    · have h := fourierInv_eq_zero hFc hc hi h0 (v := ‖x‖⁻¹ • x) (norm_smul_inv_norm hx) ‖x‖
      rwa [smul_inv_smul₀ (norm_ne_zero_iff.2 hx)] at h
  filter_upwards [hae] with x hx
  rw [hx, hzero]
  rfl

end NYMomentum.J

end
