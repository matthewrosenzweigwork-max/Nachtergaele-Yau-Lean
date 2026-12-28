module

public import NYMomentum.Defs.IteratedBlowUp
public import NYMomentum.Lib.F.WeakLimit

/-!
# Consequences of `LimitsBlowUp`

Divergence of the exponential moments and of the truncated moments (tex 1886-1903, 2459-2470), the lower bounds of tex 2756-2783.
Every statement is for general sequences of measures; it serves `t_large`, `r_static`, `c_iterated_large`, `cutoff_liminf` and `cutoff_weight`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

public section

namespace NYMomentum.F

variable {d : ℕ}

/-- (eq:limtail) implies the divergence of the exponential moments (1886-1887). -/
theorem lintegral_exp_eq_top_of_tailBlowUp {ν : Measure (Space d)} (h : TailBlowUp ν) {a : ℝ} (ha : 0 < a) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (a * ‖p‖)) ∂ν = ∞ := by
  refine top_le_iff.1 (le_of_tendsto (h a ha) (Eventually.of_forall fun M => ?_))
  rw [← setLIntegral_const]
  refine (setLIntegral_mono (by fun_prop) fun p hp => ?_).trans (setLIntegral_le_lintegral {p | M < ‖p‖} _)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hp) ha.le))

/-- (e:cut) from (eq:limtail) for every subsequential limit (1888-1903). -/
theorem cutBlowUp_of_limitsBlowUp {μ : ℕ → Measure (Space d)} (h : TightDense μ) (hl : LimitsBlowUp μ) :
    CutBlowUp μ := by
  intro a ha M hM
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := hcon
  obtain ⟨s, hs, hsC⟩ := extraction_of_frequently_atTop hC
  obtain ⟨t, ht, ν, hν, hw⟩ := exists_weak_limit (tightDense_comp h hs)
  have htail := hl (fun j => s (t j)) ν (hs.comp ht) hν hw
  have h1 := lintegral_le_of_weak (μ := fun j => μ (s (t j))) (M := fun j => M (s (t j))) (C := C) hw
    ((hs.comp ht).tendsto_atTop.eventually (eventually_isFiniteMeasure h))
    (g := fun p => Real.exp (a * ‖p‖)) (by fun_prop) (fun p => (Real.exp_pos _).le)
    (hM.comp (hs.comp ht).tendsto_atTop) (Frequently.of_forall fun j => hsC (t j))
  rw [lintegral_exp_eq_top_of_tailBlowUp htail ha] at h1
  exact absurd h1 (by simp)

/-- The conclusions of t:large and r:static pass to subsequences. -/
theorem limitsBlowUp_comp {μ : ℕ → Measure (Space d)} (h : LimitsBlowUp μ) {s : ℕ → ℕ} (hs : StrictMono s) :
    LimitsBlowUp fun j => μ (s j) :=
  fun φ ν hφ hν hw => h (fun j => s (φ j)) ν (hs.comp hφ) hν hw

/-- c:iterated for a sequence as in t:large (2459-2470). -/
theorem iteratedBlowUp_of_limitsBlowUp {μ : ℕ → Measure (Space d)} (h : TightDense μ) (hl : LimitsBlowUp μ) :
    IteratedBlowUp μ := by
  intro c hc w hw
  -- both weights dominate a multiple of `e^{c r}`
  have hdom : ∀ r : ℝ, Real.exp (c * r) ≤ Real.exp c * w r := by
    intro r
    rcases hw with rfl | rfl
    · exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hc.le)
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_nonneg hc.le (sq_nonneg (r - 1)), mul_nonneg hc.le (sq_nonneg r)]
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := hcon
  -- along suitable indices `j n → ∞` the integrals over `{|p| ≤ n}` are bounded
  have hfr : ∀ n : ℕ, ∃ᶠ j in atTop, ∫⁻ p in {p | ‖p‖ ≤ n}, ENNReal.ofReal (w ‖p‖) ∂μ j ≤ C + 1 := by
    intro n
    obtain ⟨K, hKC, hK⟩ := (hC.and_eventually (eventually_ge_atTop (n : ℝ))).exists
    have h1 : liminf (fun j => ∫⁻ p in {p | ‖p‖ ≤ K}, ENNReal.ofReal (w ‖p‖) ∂μ j) atTop < (C : ℝ≥0∞) + 1 :=
      hKC.trans_lt (ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero)
    refine (frequently_lt_of_liminf_lt (by isBoundedDefault) h1).mono fun j hj => le_trans ?_ hj.le
    exact lintegral_mono_set fun p hp => le_trans (show ‖p‖ ≤ n from hp) hK
  obtain ⟨s, hs, hsC⟩ := extraction_forall_of_frequently hfr
  have hcut := cutBlowUp_of_limitsBlowUp (tightDense_comp h hs) (limitsBlowUp_comp hl hs) c hc
    (fun n => (n : ℝ)) tendsto_natCast_atTop_atTop
  have hbd : ∀ n, ∫⁻ p in {p | ‖p‖ ≤ (n : ℝ)}, ENNReal.ofReal (Real.exp (c * ‖p‖)) ∂μ (s n) ≤
      ENNReal.ofReal (Real.exp c) * (C + 1) := by
    intro n
    calc _ ≤ ∫⁻ p in {p | ‖p‖ ≤ (n : ℝ)}, ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (w ‖p‖) ∂μ (s n) := by
          refine lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (hdom _)
      _ = ENNReal.ofReal (Real.exp c) * ∫⁻ p in {p | ‖p‖ ≤ (n : ℝ)}, ENNReal.ofReal (w ‖p‖) ∂μ (s n) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr; exact hsC n
  have := le_of_tendsto hcut (Eventually.of_forall hbd)
  exact absurd this (not_le.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)))

/-- Lower bound for the mass outside a ball along a weakly convergent sequence (open set, 2756-2759). -/
theorem measure_tail_le_liminf {μ : ℕ → Measure (Space d)} {ν : Measure (Space d)} [IsFiniteMeasure ν]
    (hw : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂μ j) atTop (𝓝 (∫ p, f p ∂ν)))
    (hfin : ∀ᶠ j in atTop, IsFiniteMeasure (μ j)) (M : ℝ) :
    ν {p | M < ‖p‖} ≤ liminf (fun j => μ j {p | M < ‖p‖}) atTop := by
  let χ : ℕ → Space d → ℝ := fun n p => min 1 (n * max 0 (‖p‖ - M))
  have hχc : ∀ n, Continuous (χ n) := fun n => by fun_prop
  have hχ0 : ∀ n p, 0 ≤ χ n p := fun n p => le_min zero_le_one (by positivity)
  have hχ1 : ∀ n p, χ n p ≤ 1 := fun n p => min_le_left _ _
  have hχs : ∀ (n : ℕ) p, ‖p‖ ≤ M → χ n p = 0 := fun n p hp => by
    have : max 0 (‖p‖ - M) = 0 := max_eq_left (by linarith)
    simp [χ, this]
  have hle : ∀ (n : ℕ) p, ENNReal.ofReal (χ n p) ≤ Set.indicator {p : Space d | M < ‖p‖} 1 p := by
    intro n p
    by_cases hp : M < ‖p‖
    · rw [Set.indicator_of_mem (by exact hp)]
      exact (ENNReal.ofReal_le_ofReal (hχ1 n p)).trans (by simp)
    · rw [hχs n p (not_lt.1 hp)]; simp
  have hms : MeasurableSet {p : Space d | M < ‖p‖} := measurableSet_lt measurable_const measurable_norm
  have key : ∀ n, ∫⁻ p, ENNReal.ofReal (χ n p) ∂ν ≤ liminf (fun j => μ j {p | M < ‖p‖}) atTop := by
    intro n
    let f : Space d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (χ n) (hχc n) 1 fun p => by
      rw [Real.norm_of_nonneg (hχ0 n p)]; exact hχ1 n p
    have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (hw f)
    have e : ∀ (κ : Measure (Space d)) [IsFiniteMeasure κ], ENNReal.ofReal (∫ p, f p ∂κ) =
        ∫⁻ p, ENNReal.ofReal (χ n p) ∂κ := fun κ _ =>
      ofReal_integral_eq_lintegral_ofReal (f.integrable κ) (Eventually.of_forall (hχ0 n))
    rw [← e ν, ← h1.liminf_eq]
    refine liminf_le_liminf (hfin.mono fun j hj => ?_)
    rw [Function.comp_apply, e (μ j), ← lintegral_indicator_one hms]
    exact lintegral_mono fun p => hle n p
  have hlim : ∀ p, Tendsto (fun n => ENNReal.ofReal (χ n p)) atTop
      (𝓝 (Set.indicator {p : Space d | M < ‖p‖} 1 p)) := by
    intro p
    by_cases hp : M < ‖p‖
    · rw [Set.indicator_of_mem (by exact hp)]
      refine tendsto_const_nhds.congr' ?_
      have hp' : 0 < ‖p‖ - M := sub_pos.2 hp
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (‖p‖ - M)⁻¹] with n hn
      have : 1 ≤ (n : ℝ) * max 0 (‖p‖ - M) := by
        rw [max_eq_right hp'.le]
        calc (1 : ℝ) = (‖p‖ - M)⁻¹ * (‖p‖ - M) := (inv_mul_cancel₀ hp'.ne').symm
          _ ≤ _ := by gcongr
      simp [χ, min_eq_left this]
    · rw [Set.indicator_of_notMem (by exact hp)]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [hχs n p (not_lt.1 hp), ENNReal.ofReal_zero]
  calc ν {p | M < ‖p‖} = ∫⁻ p, liminf (fun n => ENNReal.ofReal (χ n p)) atTop ∂ν := by
        rw [← lintegral_indicator_one hms]
        exact lintegral_congr fun p => (hlim p).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ p, ENNReal.ofReal (χ n p) ∂ν) atTop :=
        lintegral_liminf_le fun n => (hχc n).measurable.ennreal_ofReal
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall key)

/-- (2756-2764) for a general weakly convergent sequence. -/
theorem tendsto_exp_mul_liminf_of_tailBlowUp {μ : ℕ → Measure (Space d)} {ν : Measure (Space d)} [IsFiniteMeasure ν]
    (hw : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂μ j) atTop (𝓝 (∫ p, f p ∂ν)))
    (hfin : ∀ᶠ j in atTop, IsFiniteMeasure (μ j)) (h : TailBlowUp ν) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * liminf (fun j => μ j {p | M < ‖p‖}) atTop)
      atTop (𝓝 ∞) :=
  tendsto_nhds_top_mono' (h b hb) fun M => by gcongr; exact measure_tail_le_liminf hw hfin M

/-- (2771-2783): a weight that is at least `1/2` times `|p|^j` outside the ball of radius `2M` has integral larger than any exponential. -/
theorem tendsto_exp_mul_lintegral_of_tailBlowUp {ν : Measure (Space d)} (h : TailBlowUp ν) (j : ℕ) {b : ℝ} (hb : 0 < b)
    {g : ℝ → Space d → ℝ} (hg : ∀ M, 1 ≤ M → ∀ p, 2 * M ≤ ‖p‖ → 1 / 2 ≤ g M p) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) * ∫⁻ p, ENNReal.ofReal (g M p * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) := by
  have h1 := (h (b / 2) (half_pos hb)).comp (tendsto_id.const_mul_atTop (zero_lt_two' ℝ))
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / 2)) h1 (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.mul_top (by simp)] at h2
  refine tendsto_nhds_top_mono h2 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
  simp only [Function.comp_apply, id_eq]
  have e : b / 2 * (2 * M) = b * M := by ring
  rw [e, mul_left_comm]
  gcongr
  rw [← setLIntegral_const]
  refine (setLIntegral_mono' (measurableSet_lt measurable_const measurable_norm) fun p hp => ?_).trans
    (setLIntegral_le_lintegral {p | 2 * M < ‖p‖} _)
  have hp' : 2 * M ≤ ‖p‖ := le_of_lt hp
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 / 2 : ℝ) = 1 / 2 * 1 := (mul_one _).symm
    _ ≤ g M p * ‖p‖ ^ j := by
      gcongr
      · exact le_trans (by norm_num) (hg M hM p hp')
      · exact hg M hM p hp'
      · exact one_le_pow₀ (by linarith)

/-- `e^{-M²} ≤ 1/2` for `M ≥ 1`. -/
theorem exp_neg_sq_le_half {M : ℝ} (hM : 1 ≤ M) : Real.exp (-M ^ 2) ≤ 1 / 2 := by
  have h1 : (1 : ℝ) + M ^ 2 ≤ Real.exp (M ^ 2) := by linarith [Real.add_one_le_exp (M ^ 2)]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ two_pos (by nlinarith)

/-- (2771-2783) for a general measure. -/
theorem cutoff_weight_of_tailBlowUp {ν : Measure (Space d)} (h : TailBlowUp ν) (φ : ℝ → Space d → ℂ)
    (hφ : ∀ M p, 2 * M ≤ ‖p‖ → ‖φ M p‖ ≤ Real.exp (-M ^ 2)) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (‖1 - φ M p‖ * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) ∧
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (|1 - ‖φ M p‖ ^ 2| * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) := by
  constructor
  · refine tendsto_exp_mul_lintegral_of_tailBlowUp h j hb (g := fun M p => ‖1 - φ M p‖) fun M hM p hp => ?_
    have h1 := (hφ M p hp).trans (exp_neg_sq_le_half hM)
    have h2 := norm_sub_norm_le (1 : ℂ) (φ M p)
    rw [norm_one] at h2
    linarith
  · refine tendsto_exp_mul_lintegral_of_tailBlowUp h j hb (g := fun M p => |1 - ‖φ M p‖ ^ 2|) fun M hM p hp => ?_
    have h1 := (hφ M p hp).trans (exp_neg_sq_le_half hM)
    refine le_trans ?_ (le_abs_self _)
    nlinarith [norm_nonneg (φ M p)]

end NYMomentum.F

end
