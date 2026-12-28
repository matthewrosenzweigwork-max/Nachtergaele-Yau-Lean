module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Dual
public import NYMomentum.Lib.F.MollLimit

/-!
# Linear functionals of the symbol

A bounded linear functional of the symbol is given by an `L²` function of the position. A functional that vanishes on smooth test functions with
support in balls of fixed radius vanishes (partition of unity and density, tex 1861-1863). Weak form of `∫ conj f(z) a_z Ω dz = a(f) Ω`
(tex 1858-1859).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate FourierTransform ContDiff

public section

namespace NYMomentum.F

open Shared

variable {d : ℕ}

/-- a real smooth function of compact support as an element of `CcSmooth` -/
@[expose] def ofRealCc (g : Space d → ℝ) (h : ContDiff ℝ ∞ g) (h' : HasCompactSupport g) : CcSmooth d :=
  ⟨fun x => (g x : ℂ), Complex.ofRealCLM.contDiff.comp h, h'.comp_left Complex.ofReal_zero⟩

/-- `f ↦ conj (𝓕 f)` as a conjugate linear map of `L²` -/
@[expose] noncomputable def symL (d : ℕ) : OneP d →L⋆[ℂ] Sym d :=
  ((starₗᵢ ℂ : Sym d ≃ₗᵢ⋆[ℂ] Sym d).toLinearIsometry.toContinuousLinearMap).comp
    (Lp.fourierTransformₗᵢ (Space d) ℂ).toLinearIsometry.toContinuousLinearMap

theorem symL_ccLp (f : Cc d) : symL d (ccLp f) = fs f := rfl

theorem symL_surjective (u : Sym d) : ∃ h : OneP d, symL d h = u := by
  refine ⟨(Lp.fourierTransformₗᵢ (Space d) ℂ).symm (star u), ?_⟩
  change star ((Lp.fourierTransformₗᵢ (Space d) ℂ) ((Lp.fourierTransformₗᵢ (Space d) ℂ).symm (star u))) = u
  rw [LinearIsometryEquiv.apply_symm_apply, star_star]

/-- Riesz representation in position space -/
theorem exists_riesz (L : Sym d →L[ℂ] ℂ) : ∃ χ : OneP d, (∀ h : OneP d, L (symL d h) = ⟪h, χ⟫_ℂ) ∧
    ∀ f : Cc d, L (fs f) = ∫ x, conj (f.1 x) * χ x := by
  let L' : OneP d →L[ℂ] ℂ := ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toLinearIsometry.toContinuousLinearMap).comp (L.comp (symL d))
  have h1 : ∀ h : OneP d, L (symL d h) = ⟪h, (InnerProductSpace.toDual ℂ (OneP d)).symm L'⟫_ℂ := by
    intro h
    rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
    change _ = conj (conj (L (symL d h)))
    rw [Complex.conj_conj]
  refine ⟨(InnerProductSpace.toDual ℂ (OneP d)).symm L', h1, fun f => ?_⟩
  rw [← symL_ccLp, h1, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ccLp f] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

/-- locality and density: a functional that vanishes on smooth functions with small support vanishes -/
theorem clm_eq_zero_of_local (L : Sym d →L[ℂ] ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ (c : Space d) (f : CcSmooth d), (∀ x, f.1 x ≠ 0 → ‖x - c‖ ≤ r) → L (fs f.toCc) = 0) (u : Sym d) : L u = 0 := by
  obtain ⟨χ, h1, h2⟩ := exists_riesz L
  have hloc : LocallyIntegrable (χ : Space d → ℂ) volume := (Lp.memLp χ).locallyIntegrable (by norm_num)
  have hball : ∀ c : Space d, ∀ᵐ x, x ∈ ball c r → χ x = 0 := by
    intro c
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc.locallyIntegrableOn _) fun g hg hg' hs => ?_
    have h3 := h c (ofRealCc g hg hg') fun x hx => by
      have hx' : x ∈ ball c r := hs (subset_tsupport _ fun h0 => hx (by simp [ofRealCc, h0]))
      rw [← dist_eq_norm]; exact (mem_ball.1 hx').le
    rw [h2] at h3
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [ofRealCc, CcSmooth.toCc]
  obtain ⟨t, ht, hcov⟩ := TopologicalSpace.countable_cover_nhds (fun c : Space d => ball_mem_nhds c hr)
  have hall : ∀ᵐ x, ∀ c ∈ t, x ∈ ball c r → χ x = 0 := (ae_ball_iff ht).2 fun c _ => hball c
  have hχ : χ = 0 := by
    refine Lp.ext ?_
    filter_upwards [hall, Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))] with x hx h0
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (hcov.symm ▸ Set.mem_univ x : x ∈ ⋃ c ∈ t, ball c r)
    rw [h0, Pi.zero_apply]; exact hx c hc hxc
  obtain ⟨k, rfl⟩ := symL_surjective u
  rw [h1, hχ, inner_zero_right]

/-- `∫ conj f(z) e^{2πi ξ·z} dz = conj (𝓕 f ξ)` -/
theorem integral_conj_mul_chr (f : Cc d) (ξ : Space d) : ∫ z, conj (f.1 z) * chr z ξ = conj (𝓕 f.1 ξ) := by
  rw [Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul, map_mul]
  rw [mul_comm, chr, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, real_inner_comm]
  congr 2
  push_cast; ring

namespace MState

variable {κ : Measure (Space d)} [IsFiniteMeasure κ] (S : MState κ)

omit [IsFiniteMeasure κ] in
/-- the weak identity with the momentum cutoff -/
theorem integral_conj_inner_wave (f : Cc d) (Φ : S.H) (N : ℝ) :
    ∫ z, conj (f.1 z) * ⟪Φ, S.an (wave N z) S.Ω⟫_ℂ = ⟪Φ, S.an (PN N (fs f)) S.Ω⟫_ℂ := by
  let L : Sym d →L[ℂ] ℂ := (innerSL ℂ Φ).comp ((ContinuousLinearMap.apply ℂ S.H S.Ω).comp S.an)
  set χ : Sym d := (InnerProductSpace.toDual ℂ (Sym d)).symm L
  have hL : ∀ u : Sym d, ⟪Φ, S.an u S.Ω⟫_ℂ = ⟪χ, u⟫_ℂ := fun u => (InnerProductSpace.toDual_symm_apply (y := L)).symm
  set g : Space d → ℂ := fun ξ => conj (χ ξ) * (KB d N).indicator (fun _ => (1 : ℂ)) ξ
  have hone : (oneN d N : Space d → ℂ) =ᵐ[volume] (KB d N).indicator fun _ => (1 : ℂ) := indicatorConstLp_coeFn
  have hg : Integrable g := by
    refine (L2.integrable_inner (𝕜 := ℂ) χ (oneN d N)).congr ?_
    filter_upwards [hone] with ξ h
    rw [RCLike.inner_apply, h, mul_comm]
  have h1 : ∀ z, ⟪χ, wave N z⟫_ℂ = ∫ ξ, g ξ * chr z ξ := by
    intro z
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_wave N z] with ξ h
    rw [RCLike.inner_apply, h]
    by_cases hξ : ξ ∈ KB d N
    · simp only [g, Set.indicator_of_mem hξ]; ring
    · simp only [g, Set.indicator_of_notMem hξ]; ring
  have h2 : ⟪χ, PN N (fs f)⟫_ℂ = ∫ ξ, g ξ * conj (𝓕 f.1 ξ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_PN N (fs f), coeFn_fs f] with ξ h h'
    rw [RCLike.inner_apply, h]
    by_cases hξ : ξ ∈ KB d N
    · simp only [g, Set.indicator_of_mem hξ, h']; ring
    · simp only [g, Set.indicator_of_notMem hξ]; ring
  have hchr : Continuous fun p : Space d × Space d => chr p.1 p.2 := by unfold chr; fun_prop
  have hint : Integrable (Function.uncurry fun z ξ => conj (f.1 z) * (g ξ * chr z ξ)) (volume.prod volume) := by
    have h3 := (integrable_cc f).norm.mul_prod hg.norm
    refine h3.mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine ((Complex.continuous_conj.comp (f.2.1.comp continuous_fst)).aestronglyMeasurable).mul ?_
      exact (hg.aestronglyMeasurable.comp_snd).mul hchr.aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, norm_chr, mul_one, RCLike.norm_conj]; exact le_rfl
  simp only [hL, h1, h2]
  calc ∫ z, conj (f.1 z) * ∫ ξ, g ξ * chr z ξ = ∫ z, ∫ ξ, conj (f.1 z) * (g ξ * chr z ξ) := by
        simp only [integral_const_mul]
    _ = ∫ ξ, ∫ z, conj (f.1 z) * (g ξ * chr z ξ) := integral_integral_swap hint
    _ = ∫ ξ, g ξ * conj (𝓕 f.1 ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only
        rw [← integral_conj_mul_chr, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only; ring

/-- `∫ conj f(z) a_z Ω dz = a(f) Ω`, tested with a vector -/
theorem integral_conj_inner_vec (f : Cc d) (Φ : S.H) :
    ∫ z, conj (f.1 z) * ⟪Φ, S.vec z⟫_ℂ = ⟪Φ, S.an (fs f) S.Ω⟫_ℂ := by
  obtain ⟨F, hF⟩ := f.2.2.exists_bound_of_continuous f.2.1
  have hs := tendsto_sqrt_δ (κ := κ)
  have h1 : Tendsto (fun n : ℕ => ∫ z, conj (f.1 z) * ⟪Φ, S.an (wave (n : ℝ) z) S.Ω⟫_ℂ) atTop
      (𝓝 (∫ z, conj (f.1 z) * ⟪Φ, S.vec z⟫_ℂ)) := by
    have hcw : ∀ n : ℕ, Continuous fun z => S.an (wave (n : ℝ) z) S.Ω := fun n =>
      (S.an.continuous.comp (continuous_wave (n : ℝ))).clm_apply continuous_const
    have he : Tendsto (fun n : ℕ => |F| * (‖Φ‖ * √(δ κ n))) atTop (𝓝 0) := by
      simpa using (hs.const_mul ‖Φ‖).const_mul |F|
    refine tendsto_integral_of_uniform f.2.2.isCompact
      (fun n => (Complex.continuous_conj.comp f.2.1).mul (continuous_const.inner (hcw n)))
      ((Complex.continuous_conj.comp f.2.1).mul (continuous_const.inner S.continuous_vec))
      (fun n z hz => by rw [image_eq_zero_of_notMem_tsupport hz, map_zero, zero_mul])
      (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, map_zero, zero_mul]) he fun n z => ?_
    rw [← mul_sub, ← inner_sub_right, norm_mul, RCLike.norm_conj]
    refine mul_le_mul ((hF z).trans (le_abs_self F)) ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) (abs_nonneg F)
    rw [norm_sub_rev, S.norm_vec_sub_wave]
  have h2 : Tendsto (fun n : ℕ => ⟪Φ, S.an (PN (n : ℝ) (fs f)) S.Ω⟫_ℂ) atTop (𝓝 ⟪Φ, S.an (fs f) S.Ω⟫_ℂ) := by
    have h3 : Tendsto (fun n : ℕ => S.an (PN (n : ℝ) (fs f)) S.Ω) atTop (𝓝 (S.an (fs f) S.Ω)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have he : Tendsto (fun n : ℕ => n1 f * √(δ κ n)) atTop (𝓝 0) := by simpa using hs.const_mul (n1 f)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) he
      have h4 := S.norm_an_sub_PN_le (fs f) (n1_nonneg f) (ae_norm_fs_le f) n
      rwa [map_sub, sub_apply, norm_sub_rev] at h4
    exact tendsto_const_nhds.inner h3
  simp only [S.integral_conj_inner_wave] at h1
  exact tendsto_nhds_unique h1 h2

end MState

end NYMomentum.F

end
