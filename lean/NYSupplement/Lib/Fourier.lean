module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import NYSupplement.Defs.IsMomentumCutoff
public import NYSupplement.Defs.IsSeed
public import NYSupplement.Defs.NyCutoff
public import NYSupplement.Defs.Scaled
public import NYSupplement.Defs.SeedMoment

/-!
# The Fourier transform of the cutoff

`ft_nyCutoff`: `φ̂_M(p) = (2π)^{-d} ∫ ĥ_M(p - u/λ) ĝ(u)² du` with `λ = e^{M²}`.
-/

open MeasureTheory Filter Topology FourierTransform
open scoped ENNReal InnerProductSpace Convolution SchwartzMap

public section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

theorem two_pi_ne : (2 * Real.pi) ≠ 0 := by positivity

theorem ft_eq_fourier (f : Space d → ℂ) (p : Space d) : ft f p = 𝓕 f ((2 * Real.pi)⁻¹ • p) := by
  rw [Real.fourier_eq', ft]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [smul_eq_mul, inner_smul_right, real_inner_comm p x]
  congr 2
  have : ((-2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪p, x⟫_ℝ) : ℝ)) = -⟪p, x⟫_ℝ := by field_simp
  rw [this]; push_cast; ring

theorem ftInv_eq_fourierInv (F : Space d → ℂ) (x : Space d) :
    ftInv F x = 𝓕⁻ (fun q => F ((2 * Real.pi) • q)) x := by
  rw [Real.fourierInv_eq', ftInv]
  have h := Measure.integral_comp_smul (volume : Measure (Space d))
    (fun p => Complex.exp (Complex.I * ((⟪p, x⟫_ℝ : ℝ) : ℂ)) * F p) (2 * Real.pi)
  have e : (∫ q : Space d, Complex.exp (((2 * Real.pi * ⟪q, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • F ((2 * Real.pi) • q)) =
      ∫ q : Space d, Complex.exp (Complex.I * ((⟪(2 * Real.pi) • q, x⟫_ℝ : ℝ) : ℂ)) * F ((2 * Real.pi) • q) := by
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    rw [mul_comm Complex.I]
  rw [e, h, finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity), Complex.real_smul, Complex.ofReal_inv]

theorem IsSeed.hasCompactSupport {g : Space d → ℂ} (hg : IsSeed g) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) 2) fun x hx => by
    by_contra h
    exact hx (hg.support x (by simpa using h))

theorem IsMomentumCutoff.hasCompactSupport {M : ℝ} {H : Space d → ℂ} (hH : IsMomentumCutoff M H) : HasCompactSupport H :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) (2 * M)) fun x hx => by
    by_contra h
    exact hx (hH.zero x (by simpa using (not_le.1 (by simpa using h)).le))

/-- `f̂` is a Schwartz function for `f` smooth with compact support. -/
theorem exists_schwartz {f : Space d → ℂ} (hc : HasCompactSupport f) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ∃ S : 𝓢(Space d, ℂ), ∀ u, S u = ft f u := by
  let e : Space d ≃L[ℝ] Space d := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero two_pi_ne))
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (𝓕 (hc.toSchwartzMap hs)), fun u => ?_⟩
  rw [ft_eq_fourier, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, SchwartzMap.fourier_coe]
  rfl

theorem ft_ftInv_of_schwartz {H : Space d → ℂ} (hc : HasCompactSupport H) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (p : Space d) : ft (ftInv H) p = H p := by
  have hc' : HasCompactSupport fun q : Space d => H ((2 * Real.pi) • q) := hc.comp_smul two_pi_ne
  have hs' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : Space d => H ((2 * Real.pi) • q) := hs.comp (contDiff_const_smul _)
  set S := hc'.toSchwartzMap hs'
  have h1 : ftInv H = 𝓕⁻ (S : Space d → ℂ) := funext fun x => ftInv_eq_fourierInv H x
  rw [ft_eq_fourier, h1, ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  change H ((2 * Real.pi) • (2 * Real.pi)⁻¹ • p) = H p
  rw [smul_inv_smul₀ two_pi_ne]

theorem ft_dilate (g : Space d → ℂ) {lam : ℝ} (hl : 0 < lam) (k : Space d) :
    ft (dilate g lam) k = ((lam ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ft g (lam • k) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space d))
    (fun x => Complex.exp (-(Complex.I * ((⟪lam • k, x⟫_ℝ : ℝ) : ℂ))) * g x) hl.le
  rw [finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul] at h
  have e : ft (dilate g lam) k = ((lam ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ∫ x : Space d, Complex.exp (-(Complex.I * ((⟪lam • k, lam⁻¹ • x⟫_ℝ : ℝ) : ℂ))) * g (lam⁻¹ • x) := by
    rw [ft, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [dilate, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [inv_mul_cancel_left₀ hl.ne']; ring
  rw [e, h, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_add hl]
  congr 3
  ring

theorem dilate_props {g : Space d → ℂ} (hg : IsSeed g) {lam : ℝ} (hl : 0 < lam) :
    Continuous (dilate g lam) ∧ HasCompactSupport (dilate g lam) :=
  ⟨continuous_const.mul (hg.smooth.continuous.comp (continuous_const_smul _)),
    (hg.hasCompactSupport.comp_smul (inv_ne_zero hl.ne')).mul_left⟩

/-- `(φ̂ for φ = G · ftInv H) = (2π)^{-d} ∫ H(p - k) Ĝ(k) dk`. -/
theorem ft_mul_ftInv {G H : Space d → ℂ} (hG : Integrable G) (hH : Integrable H) (p : Space d) :
    ft (fun x => G x * ftInv H x) p = (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * ∫ k, H (p - k) * ft G k := by
  have hi : Integrable (fun z : Space d × Space d =>
      Complex.exp (-(Complex.I * ((⟪p - z.2, z.1⟫_ℝ : ℝ) : ℂ))) * (G z.1 * H z.2)) (volume.prod volume) := by
    refine (hG.mul_prod hH).bdd_mul (c := 1) (by fun_prop) (.of_forall fun z => ?_)
    rw [Complex.norm_exp]; simp
  calc ft (fun x => G x * ftInv H x) p
      = ∫ x, (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * ∫ q, Complex.exp (-(Complex.I * ((⟪p - q, x⟫_ℝ : ℝ) : ℂ))) * (G x * H q) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [ftInv]
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun q => ?_)
        simp only [inner_sub_left, Complex.ofReal_sub]
        rw [show -(Complex.I * (((⟪p, x⟫_ℝ : ℝ) : ℂ) - ((⟪q, x⟫_ℝ : ℝ) : ℂ))) =
          -(Complex.I * ((⟪p, x⟫_ℝ : ℝ) : ℂ)) + Complex.I * ((⟪q, x⟫_ℝ : ℝ) : ℂ) by ring, Complex.exp_add]
        ring
    _ = (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * ∫ q, H q * ft G (p - q) := by
        rw [integral_const_mul, integral_integral_swap hi]
        congr 1
        refine integral_congr_ae (.of_forall fun q => ?_)
        simp only [ft]
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only; ring
    _ = _ := by
        congr 1
        rw [← integral_sub_left_eq_self _ volume p]
        simp

/-- `φ̂_M(p) = (2π)^{-d} ∫ ĥ_M(p - u/λ) ĝ(u)² du`. -/
theorem ft_nyCutoff {g : Space d → ℂ} (hg : IsSeed g) {M : ℝ} {H : Space d → ℂ} (hH : IsMomentumCutoff M H) (p : Space d) :
    ft (nyCutoff g H M) p = (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * ∫ u, H (p - (Real.exp (M ^ 2))⁻¹ • u) * ft g u ^ 2 := by
  set lam := Real.exp (M ^ 2)
  have hl : 0 < lam := Real.exp_pos _
  obtain ⟨c1, c2⟩ := dilate_props hg hl
  have i1 : Integrable (dilate g lam) := c1.integrable_of_hasCompactSupport c2
  have iH : Integrable H := hH.smooth.continuous.integrable_of_hasCompactSupport hH.hasCompactSupport
  have h1 := ft_mul_ftInv (i1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) i1) iH p
  have h2 : ∀ k, ft (dilate g lam ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] dilate g lam) k = ((lam ^ d : ℝ) : ℂ) * ft g (lam • k) ^ 2 := by
    intro k
    rw [ft_eq_fourier, Real.fourier_mul_convolution_eq i1 i1, ← ft_eq_fourier, ft_dilate g hl]
    rw [show ∀ a b : ℂ, a * b * (a * b) = a * a * b ^ 2 by intros; ring, ← Complex.ofReal_mul, ← Real.rpow_add hl, add_halves, Real.rpow_natCast]
  change ft (fun x => _ * ftInv H x) p = _
  rw [h1]
  congr 1
  have h3 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space d)) (fun k => H (p - k) * ft g (lam • k) ^ 2) hl.le
  rw [finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul, ← integral_const_mul] at h3
  simp only [smul_inv_smul₀ hl.ne'] at h3
  rw [h3]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only [h2]; ring

end NYSupplement

end
