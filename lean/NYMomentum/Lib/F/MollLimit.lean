module

public import NYMomentum.Defs.PairTerm
public import NYMomentum.Defs.ThirdTerm
public import NYMomentum.Lib.F.ThirdApprox

/-!
# Removal of the mollifier

The mollified fields `a(φ_{η,z}) Ω` converge to `a_z Ω` uniformly in `z` (second line of (eq:car), tex 1705-1712), hence the mollified terms
`pairTerm` and `thirdTerm` converge to the expressions `pairL` and `thirdL` with `a_z Ω` in place of the mollified fields.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate FourierTransform Pointwise

@[expose] public noncomputable section

namespace NYMomentum.F

open Shared

variable {d : ℕ} {R : ℝ}

/-! ### The mollifier -/

theorem fourier_mollifier_at (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (ξ : Space d) :
    𝓕 (φ.at η 0).1 ξ = 𝓕 (fun x => (φ.toFun x : ℂ)) (η.1 • ξ) := by
  have h := TauCeti.fourier_inv_pow_finrank_smul_comp_inv_smul (fun x : Space d => (φ.toFun x : ℂ)) η.2 ξ
  rw [finrank_euclideanSpace, Fintype.card_fin] at h
  have e : (φ.at η 0).1 = fun x : Space d => (η.1 ^ d)⁻¹ • ((φ.toFun (η.1⁻¹ • x) : ℝ) : ℂ) := by
    funext x
    simp [Mollifier.at, Complex.real_smul]
  rw [← h, e]

theorem integrable_mollifier (φ : Mollifier d) : Integrable fun x => (φ.toFun x : ℂ) :=
  (φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact).ofReal

theorem fourier_mollifier_zero (φ : Mollifier d) : 𝓕 (fun x => (φ.toFun x : ℂ)) 0 = 1 := by
  rw [Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
  rw [integral_complex_ofReal, φ.integral, Complex.ofReal_one]

theorem norm_fourier_mollifier_le (φ : Mollifier d) (ξ : Space d) : ‖𝓕 (fun x => (φ.toFun x : ℂ)) ξ‖ ≤ 1 := by
  refine (Real.norm_fourier_le_integral_norm _ ξ).trans_eq ?_
  simp only [Complex.norm_real, Real.norm_of_nonneg (φ.nonneg _), φ.integral]

/-- the filter `η → 0+` -/
abbrev lη : Filter {η : ℝ // 0 < η} := comap Subtype.val (𝓝 0)

instance : NeBot lη := by
  rw [comap_neBot_iff]
  intro t ht
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 ht
  exact ⟨⟨ε / 2, half_pos hε⟩, h (by rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hε).le]; exact half_lt_self hε)⟩

/-- the squared distance of `a(φ_{η,z}) Ω` and `a_z Ω` -/
def mErr (κ : Measure (Space d)) (φ : Mollifier d) (η : {η : ℝ // 0 < η}) : ℝ :=
  ∫ ξ, ‖1 - conj (𝓕 (fun x => (φ.toFun x : ℂ)) (η.1 • ξ))‖ ^ 2 ∂κ

theorem tendsto_mErr (κ : Measure (Space d)) [IsFiniteMeasure κ] (φ : Mollifier d) : Tendsto (mErr κ φ) lη (𝓝 0) := by
  have hc : Continuous (𝓕 (fun x => (φ.toFun x : ℂ)) : Space d → ℂ) := (integrable_mollifier φ).continuous_fourier
  have h0 : ∫ _ξ : Space d, (0 : ℝ) ∂κ = 0 := integral_zero _ _
  suffices key : Tendsto (mErr κ φ) lη (𝓝 (∫ _ξ : Space d, (0 : ℝ) ∂κ)) by rwa [h0] at key
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (4 : ℝ)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun η => ?_
    have : Continuous fun ξ : Space d => ‖1 - conj (𝓕 (fun x => (φ.toFun x : ℂ)) (η.1 • ξ))‖ ^ 2 :=
      ((continuous_const.sub (Complex.continuous_conj.comp (hc.comp (continuous_const_smul η.1)))).norm).pow 2
    exact this.aestronglyMeasurable
  · refine Eventually.of_forall fun η => Eventually.of_forall fun ξ => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := norm_sub_le (1 : ℂ) (conj (𝓕 (fun x => (φ.toFun x : ℂ)) (η.1 • ξ)))
    rw [norm_one, RCLike.norm_conj] at h1
    have h2 := norm_fourier_mollifier_le φ (η.1 • ξ)
    nlinarith [norm_nonneg (1 - conj (𝓕 (fun x => (φ.toFun x : ℂ)) (η.1 • ξ)))]
  · exact integrable_const _
  · refine Eventually.of_forall fun ξ => ?_
    have h1 : Continuous fun t : ℝ => ‖1 - conj (𝓕 (fun x => (φ.toFun x : ℂ)) (t • ξ))‖ ^ 2 :=
      ((continuous_const.sub (Complex.continuous_conj.comp (hc.comp (continuous_id.smul continuous_const)))).norm).pow 2
    have h2 := (h1.tendsto 0).comp (tendsto_comap (f := (Subtype.val : {η : ℝ // 0 < η} → ℝ)) (x := 𝓝 0))
    have h3 : ‖1 - conj (𝓕 (fun x => (φ.toFun x : ℂ)) ((0 : ℝ) • ξ))‖ ^ 2 = 0 := by
      rw [zero_smul, fourier_mollifier_zero]; simp
    rw [h3] at h2
    exact h2

namespace MState

variable {κ : Measure (Space d)} [IsFiniteMeasure κ] (S : MState κ)

/-- second line of (eq:car), before the limit -/
theorem norm_vec_sub_moll (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (z : Space d) :
    ‖S.vec z - S.an (fs (φ.at η z)) S.Ω‖ = √(mErr κ φ η) := by
  rw [← Real.sqrt_sq (norm_nonneg (S.vec z - S.an (fs (φ.at η z)) S.Ω)), S.norm_vec_sub_sq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [S.ae_of_ae (coeFn_fs (φ.at η z))] with ξ h
  rw [h, mollifier_at_eq_tr, fourier_tr, map_mul, conj_chr, neg_neg, fourier_mollifier_at]
  rw [show chr z ξ - chr z ξ * conj (𝓕 (fun x => (φ.toFun x : ℂ)) (η.1 • ξ)) =
    chr z ξ * (1 - conj (𝓕 (fun x => (φ.toFun x : ℂ)) (η.1 • ξ))) by ring, norm_mul, norm_chr, one_mul]

omit [IsFiniteMeasure κ] in
theorem continuous_moll (φ : Mollifier d) (η : {η : ℝ // 0 < η}) : Continuous fun z => S.an (fs (φ.at η z)) S.Ω := by
  have h : Continuous fun z => ccLp (φ.at η z) :=
    (continuous_ccLp_tr (φ.at η 0)).congr fun z => by rw [mollifier_at_eq_tr φ η z]
  exact (S.an.continuous.comp (continuous_fs_of h)).clm_apply continuous_const

end MState

/-- uniform convergence of integrands supported in a fixed compact set -/
theorem tendsto_integral_of_uniform {ι : Type*} {l : Filter ι} {F : ι → Space d → ℂ} {G : Space d → ℂ} {K : Set (Space d)}
    (hK : IsCompact K) (hF : ∀ i, Continuous (F i)) (hG : Continuous G) (hF0 : ∀ i, ∀ z ∉ K, F i z = 0)
    (hG0 : ∀ z ∉ K, G z = 0) {e : ι → ℝ} (he : Tendsto e l (𝓝 0)) (h : ∀ i z, ‖F i z - G z‖ ≤ e i) :
    Tendsto (fun i => ∫ z, F i z) l (𝓝 (∫ z, G z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun i => e i * (volume : Measure (Space d)).real K) l (𝓝 0) := by simpa using he.mul_const _
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hF0 i), ← setIntegral_eq_integral_of_forall_compl_eq_zero hG0,
    ← integral_sub ((hF i).continuousOn.integrableOn_compact hK) (hG.continuousOn.integrableOn_compact hK)]
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun z _ => h i z

/-- the set of `z` for which `W_z f` does not vanish -/
theorem mulAt_eq_zero (W : Interaction d R) (f : Cc d) {z : Space d} (hz : z ∉ tsupport f.1 + closedBall (0 : Space d) R) :
    ∀ x, (W.mulAt z f).1 x = 0 := by
  intro x
  change (W.toFun (x - z) : ℂ) * f.1 x = 0
  by_cases hx : f.1 x = 0
  · rw [hx, mul_zero]
  · have h1 : R < ‖x - z‖ := by
      by_contra h
      refine hz ⟨x, subset_tsupport _ hx, z - x, ?_, by simp⟩
      rw [mem_closedBall_zero_iff, norm_sub_rev]; exact not_lt.1 h
    rw [interaction_eq_zero W h1, Complex.ofReal_zero, zero_mul]

theorem fs_eq_zero {f : Cc d} (h : ∀ x, f.1 x = 0) : fs f = 0 := by
  rw [← norm_eq_zero, norm_fs, norm_eq_zero]
  refine Lp.ext ?_
  filter_upwards [coeFn_ccLp f, Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))] with x h1 h2
  rw [h1, h2, h x]; rfl

theorem isCompact_nbhd (f : Cc d) : IsCompact (tsupport f.1 + closedBall (0 : Space d) R) :=
  f.2.2.isCompact.add (isCompact_closedBall _ _)

end NYMomentum.F

end
