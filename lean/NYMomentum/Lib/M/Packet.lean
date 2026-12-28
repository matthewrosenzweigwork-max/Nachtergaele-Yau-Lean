module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import NYMomentum.Lib.G.Calculus
public import NYMomentum.Lib.I.BoxFourier
public import NYMomentum.Lib.M.SmoothPot

/-!
# Small packets on the torus

A fixed radial bump, scaled to radius `ℓ / 4` and periodized. The ratio of `∫ |∂ᵢ f|²` and `∫ f²` is
`ℓ⁻²` times a constant.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- The periodized interaction at a point given by a representative that is not too large. -/
theorem periodic_cov_eq (W : Interaction d R) {y : Space d} (hy : ∀ i, |y.ofLp i| < L - R) :
    W.periodic L (I.cov d L y) = W.toFun y := by
  have hL0 : 0 < L := Fact.out
  have h := A.periodic_coe (L := L) W y.ofLp
  refine h.trans ?_
  rw [tsum_eq_single (0 : Mode d)]
  · congr 1
    ext i
    simp
  · intro k hk
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    refine image_eq_zero_of_notMem_tsupport fun h1 => ?_
    have h2 := W.support' h1
    rw [mem_closedBall_zero_iff] at h2
    have h3 := (PiLp.norm_apply_le (WithLp.toLp 2 y.ofLp + WithLp.toLp 2 fun i => L * (k i : ℝ)) i).trans h2
    rw [Real.norm_eq_abs] at h3
    change |y.ofLp i + L * (k i : ℝ)| ≤ R at h3
    have h4 : (1 : ℝ) ≤ |(k i : ℝ)| := by
      have h : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
      exact_mod_cast h
    have h5 : L ≤ |L * (k i : ℝ)| := by
      rw [abs_mul, abs_of_pos hL0]
      exact le_mul_of_one_le_right hL0.le h4
    have h6 := abs_sub_abs_le_abs_add (L * (k i : ℝ)) (y.ofLp i)
    rw [add_comm (L * (k i : ℝ))] at h6
    linarith [hy i]

/-- The fixed radial bump: `1` on the ball of radius `1/8`, supported in the ball of radius `1/4`. -/
noncomputable def chi (d : ℕ) : ContDiffBump (0 : Space d) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

theorem chi_eq_zero {y : Space d} (hy : 1 / 4 < ‖y‖) : chi d y = 0 :=
  (chi d).zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)

theorem fderiv_chi_eq_zero {y : Space d} (hy : 1 / 4 < ‖y‖) : fderiv ℝ (chi d) y = 0 := by
  have h : (chi d : Space d → ℝ) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact chi_eq_zero hz
  rw [h.fderiv_eq]; simp

/-- The packet of radius `ℓ / 4` at the origin of the torus. -/
@[expose] noncomputable def pk (ℓ : ℝ) (x : Torus d L) : ℝ := chi d (ℓ⁻¹ • rep x)

/-- Its derivative in the `i`-th coordinate. -/
@[expose] noncomputable def dpk (ℓ : ℝ) (i : Fin d) (x : Torus d L) : ℝ :=
  ℓ⁻¹ * fderiv ℝ (chi d) (ℓ⁻¹ • rep x) (EuclideanSpace.single i 1)

/-- The scaled bump as an interaction. -/
noncomputable def chiI (d : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) : Interaction d (ℓ / 4) where
  toFun y := chi d (ℓ⁻¹ • y)
  continuous' := (chi d).continuous.comp (continuous_const_smul _)
  even' y := by rw [smul_neg]; exact (chi d).neg _
  support' := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra! h
    refine hy (chi_eq_zero ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, lt_div_iff₀ hℓ]
    linarith

theorem chiI_apply {ℓ : ℝ} (hℓ : 0 < ℓ) (y : Space d) : (chiI d hℓ).toFun y = chi d (ℓ⁻¹ • y) := by
  rw [chiI]

theorem contDiff_chiI {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chiI d hℓ).toFun := by
  have h : (chiI d hℓ).toFun = fun y => chi d (ℓ⁻¹ • y) := funext fun y => chiI_apply hℓ y
  rw [h]
  exact (chi d).contDiff.comp (contDiff_const_smul _)

theorem pk_eq_periodic {ℓ : ℝ} (hℓ : 0 < ℓ) (hL : ℓ < 2 * L) (x : Torus d L) :
    pk ℓ x = (chiI d hℓ).periodic L x := by
  rw [pk, ← chiI_apply hℓ, J.periodic_eq_rep _ (by linarith) x]

theorem pk_cov {ℓ : ℝ} (hℓ : 0 < ℓ) (hL : ℓ < 2 * L) {y : Space d}
    (hy : ∀ i, |y.ofLp i| < L - ℓ / 4) : pk ℓ (I.cov d L y) = chi d (ℓ⁻¹ • y) := by
  rw [pk_eq_periodic hℓ hL, periodic_cov_eq _ hy, chiI_apply]

theorem norm_rep_le_of_pk {ℓ : ℝ} (hℓ : 0 < ℓ) {x : Torus d L} (h : pk ℓ x ≠ 0) :
    ‖rep x‖ ≤ ℓ / 4 := by
  by_contra! h1
  refine h (chi_eq_zero ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, lt_div_iff₀ hℓ]
  linarith

theorem norm_rep_le_of_dpk {ℓ : ℝ} (hℓ : 0 < ℓ) {i : Fin d} {x : Torus d L} (h : dpk ℓ i x ≠ 0) :
    ‖rep x‖ ≤ ℓ / 4 := by
  by_contra! h1
  refine h ?_
  rw [dpk, fderiv_chi_eq_zero]
  · simp
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, lt_div_iff₀ hℓ]
    linarith

/-- The packet is differentiable along the coordinate directions. -/
theorem hasDerivAt_pk {ℓ : ℝ} (hℓ : 0 < ℓ) (hL : ℓ < 2 * L) (i : Fin d) (x : Torus d L) :
    HasDerivAt (fun t : ℝ => pk ℓ (x + Pi.single i (t : AddCircle L))) (dpk ℓ i x) 0 := by
  have h1 (t : ℝ) : x + Pi.single i (t : AddCircle L) =
      I.cov d L (rep x + t • EuclideanSpace.single i 1) := by
    conv_lhs => rw [← I.cov_rep x]
    funext k
    by_cases hk : k = i
    · subst hk; simp [I.cov]
    · simp [I.cov, hk]
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, pk ℓ (x + Pi.single i (t : AddCircle L)) =
      chi d (ℓ⁻¹ • (rep x + t • EuclideanSpace.single i 1)) := by
    have h0 : 0 < L / 2 - ℓ / 4 := by linarith
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h0] with t ht
    rw [h1, pk_cov hℓ hL]
    intro k
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have h3 := J.abs_rep_apply_le x k
    have h4 : |(t • EuclideanSpace.single i (1 : ℝ) : Space d).ofLp k| ≤ |t| := by
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [PiLp.add_apply]
    calc _ ≤ |(rep x).ofLp k| + |(t • EuclideanSpace.single i (1 : ℝ) : Space d).ofLp k| :=
          abs_add_le _ _
      _ < _ := by linarith
  have h5 : HasDerivAt (fun t : ℝ => ℓ⁻¹ • (rep x + t • EuclideanSpace.single i (1 : ℝ)))
      (ℓ⁻¹ • EuclideanSpace.single i 1) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
      (rep x)).const_smul ℓ⁻¹
    rw [one_smul] at h
    exact h
  have h6 : HasFDerivAt (chi d) (fderiv ℝ (chi d) (ℓ⁻¹ • rep x))
      (ℓ⁻¹ • (rep x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))) := by
    rw [zero_smul, add_zero]
    exact ((chi d).contDiff (n := 1)).differentiable one_ne_zero |>.differentiableAt.hasFDerivAt
  have h7 := h6.comp_hasDerivAt (0 : ℝ) h5
  rw [map_smul, smul_eq_mul] at h7
  exact h7.congr_of_eventuallyEq h2

/-- Integrals over the torus of functions of `rep x` with small support. -/
theorem integral_rep {F : Space d → ℝ} (hF : Continuous F) {r : ℝ} (hr : r < L / 2)
    (h0 : ∀ y, r < ‖y‖ → F y = 0) : ∫ x : Torus d L, F (rep x) = ∫ y, F y := by
  have hm : AEStronglyMeasurable (fun x : Torus d L => F (rep x)) volume :=
    (hF.measurable.comp I.measurable_rep).aestronglyMeasurable
  rw [I.integral_cov hm]
  have h1 : ∫ y in I.cbox d L, F (rep (I.cov d L y)) = ∫ y in I.cbox d L, F y :=
    setIntegral_congr_fun I.measurableSet_cbox fun y hy => by
      rw [I.rep_cov hy]
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => h0 y ?_
  by_contra! h2
  refine hy fun i => ?_
  have h3 := (PiLp.norm_apply_le y i).trans h2
  rw [Real.norm_eq_abs, abs_le] at h3
  exact ⟨by linarith, by linarith⟩

/-- The normalization of the bump. -/
noncomputable def chiA (d : ℕ) : ℝ := ∫ y : Space d, chi d y ^ 2

/-- The kinetic constant of the bump. -/
noncomputable def chiB (d : ℕ) (i : Fin d) : ℝ :=
  ∫ y : Space d, fderiv ℝ (chi d) y (EuclideanSpace.single i 1) ^ 2

theorem chiA_pos : 0 < chiA d := by
  rw [chiA]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
    ((chi d).continuous.pow 2) ?_ (fun y => sq_nonneg _) ?_
  · exact (chi d).hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  · have : chi d (0 : Space d) = 1 :=
      (chi d).one_of_mem_closedBall (Metric.mem_closedBall_self (chi d).rIn_pos.le)
    rw [this]; norm_num

theorem chiB_nonneg (i : Fin d) : 0 ≤ chiB d i := integral_nonneg fun _ => sq_nonneg _

theorem integral_pk_sq {ℓ : ℝ} (hℓ : 0 < ℓ) (hL : ℓ < 2 * L) :
    ∫ x : Torus d L, pk ℓ x ^ 2 = ℓ ^ d * chiA d := by
  have h := integral_rep (L := L) (F := fun y : Space d => chi d (ℓ⁻¹ • y) ^ 2)
    (((chi d).continuous.comp (continuous_const_smul _)).pow 2) (r := ℓ / 4) (by linarith)
    fun y hy => by
      rw [chi_eq_zero, zero_pow two_ne_zero]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, lt_div_iff₀ hℓ]
      linarith
  refine h.trans ?_
  have h1 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space d))
    (fun y => chi d y ^ 2) hℓ.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h1
  exact h1

theorem integral_dpk_sq {ℓ : ℝ} (hℓ : 0 < ℓ) (hL : ℓ < 2 * L) (i : Fin d) :
    ∫ x : Torus d L, dpk ℓ i x ^ 2 = ℓ⁻¹ ^ 2 * (chiB d i / chiA d) * ∫ x : Torus d L, pk ℓ x ^ 2 := by
  have hc : Continuous fun y : Space d => fderiv ℝ (chi d) y (EuclideanSpace.single i 1) :=
    (((chi d).contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_rep (L := L)
    (F := fun y : Space d => (ℓ⁻¹ * fderiv ℝ (chi d) (ℓ⁻¹ • y) (EuclideanSpace.single i 1)) ^ 2)
    ((continuous_const.mul (hc.comp (continuous_const_smul _))).pow 2) (r := ℓ / 4) (by linarith)
    fun y hy => by
      rw [fderiv_chi_eq_zero]
      · simp
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, lt_div_iff₀ hℓ]
        linarith
  refine h.trans ?_
  have h1 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space d))
    (fun y => fderiv ℝ (chi d) y (EuclideanSpace.single i 1) ^ 2) hℓ.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h1
  simp only [mul_pow]
  rw [integral_const_mul, h1, integral_pk_sq hℓ hL, chiB]
  have := (chiA_pos (d := d)).ne'
  field_simp

theorem continuous_pk {ℓ : ℝ} (hℓ : 0 < ℓ) (hL : ℓ < 2 * L) :
    Continuous (pk ℓ : Torus d L → ℝ) := by
  rw [show (pk ℓ : Torus d L → ℝ) = (chiI d hℓ).periodic L from funext (pk_eq_periodic hℓ hL)]
  exact A.continuous_periodic _

theorem measurable_dpk (ℓ : ℝ) (i : Fin d) : Measurable (dpk ℓ i : Torus d L → ℝ) := by
  have hc : Continuous fun y : Space d => fderiv ℝ (chi d) y (EuclideanSpace.single i 1) :=
    (((chi d).contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact ((continuous_const.mul (hc.comp (continuous_const_smul ℓ⁻¹))).measurable).comp
    I.measurable_rep

/-- The derivative of a packet is square integrable. -/
theorem integrable_dpk_sq (ℓ : ℝ) (i : Fin d) :
    Integrable (fun x : Torus d L => dpk ℓ i x ^ 2) volume := by
  have hc : Continuous fun y : Space d => fderiv ℝ (chi d) y :=
    ((chi d).contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := ((chi d).hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hc
  refine Integrable.of_bound ((measurable_dpk ℓ i).pow_const 2).aestronglyMeasurable
    ((|ℓ⁻¹| * (M * 1)) ^ 2) (ae_of_all _ fun x => ?_)
  rw [norm_pow, dpk, norm_mul, Real.norm_eq_abs ℓ⁻¹]
  have h1 := (fderiv ℝ (chi d) (ℓ⁻¹ • rep x)).le_of_opNorm_le (hM _) (EuclideanSpace.single i 1)
  have h2 : ‖(EuclideanSpace.single i (1 : ℝ) : Space d)‖ = 1 := by simp
  rw [h2] at h1
  gcongr

theorem integrable_pk_sq {ℓ : ℝ} (hℓ : 0 < ℓ) (hL : ℓ < 2 * L) :
    Integrable (fun x : Torus d L => pk ℓ x ^ 2) volume :=
  ((continuous_pk hℓ hL).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end NYMomentum.M

end
