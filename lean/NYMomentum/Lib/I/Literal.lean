module

public import NYMomentum.Lib.I.LiteralPlancherel
public import NYMomentum.Defs.DensityMatrixProb
public import NYMomentum.Lib.A.PropagatorSector
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The literal reading excludes every state with particles

If `∫ e^{c|p|²} |⟪u_p, g⟫|² dp < ∞`, the extension of `g` by zero is an entire function on every line
and vanishes outside the box, so `g = 0`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate FourierTransform

public section

namespace NYMomentum.I

open B

/-- Exponentially integrable densities have entire Fourier integrals. -/
theorem differentiable_integral_exp {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℂ}
    {q : α → ℝ} (hh : AEStronglyMeasurable h μ) (hq : AEStronglyMeasurable q μ)
    (hint : ∀ b : ℝ, Integrable (fun a => Real.exp (b * |q a|) * ‖h a‖) μ) :
    Differentiable ℂ fun z : ℂ => ∫ a, Complex.exp (Complex.I * z * q a) * h a ∂μ := by
  intro z₀
  have hqc : AEStronglyMeasurable (fun a => (q a : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hq
  have hm (z : ℂ) : AEStronglyMeasurable (fun a => Complex.exp (Complex.I * z * q a) * h a) μ :=
    (Complex.continuous_exp.comp_aestronglyMeasurable (hqc.const_mul _)).mul hh
  have hb (z : ℂ) (a : α) : ‖Complex.exp (Complex.I * z * q a) * h a‖ ≤
      Real.exp (‖z‖ * |q a|) * ‖h a‖ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((Complex.norm_exp_le_exp_norm _).trans ?_) (norm_nonneg _)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ)
    (F := fun z a => Complex.exp (Complex.I * z * q a) * h a)
    (F' := fun z a => Complex.exp (Complex.I * z * q a) * (Complex.I * q a) * h a) (x₀ := z₀)
    (bound := fun a => Real.exp ((‖z₀‖ + 2) * |q a|) * ‖h a‖)
    (Metric.ball_mem_nhds z₀ one_pos) (.of_forall hm)
    ((hint ‖z₀‖).mono' (hm z₀) (.of_forall (hb z₀)))
    (((Complex.continuous_exp.comp_aestronglyMeasurable (hqc.const_mul _)).mul
      (hqc.const_mul _)).mul hh)
    (.of_forall fun a z hz => ?_) (hint _) (.of_forall fun a z _ => ?_)
  · exact key.2.differentiableAt
  · have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 := norm_sub_norm_le z z₀
      have h2 := mem_ball_iff_norm.1 hz
      linarith
    have h1 : ‖Complex.exp (Complex.I * z * q a) * (Complex.I * q a) * h a‖ =
        |q a| * ‖Complex.exp (Complex.I * z * q a) * h a‖ := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      ring
    rw [h1]
    calc |q a| * ‖Complex.exp (Complex.I * z * q a) * h a‖
        ≤ Real.exp |q a| * (Real.exp ((‖z₀‖ + 1) * |q a|) * ‖h a‖) := by
          refine mul_le_mul ((Real.add_one_le_exp _).trans' (by linarith)) ((hb z a).trans ?_)
            (norm_nonneg _) (Real.exp_pos _).le
          gcongr
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  · have h1 : HasDerivAt (fun z : ℂ => Complex.I * z * q a) (Complex.I * q a) z := by
      simpa using ((hasDerivAt_id z).const_mul Complex.I).mul_const (q a : ℂ)
    exact h1.cexp.mul_const (h a)

/-- Gaussian weighted square integrability gives every exponential moment. -/
theorem integrable_exp_mul_norm {d : ℕ} {Φ : Space d → ℂ} (hΦ : Continuous Φ) {c : ℝ} (hc : 0 < c)
    (h : Integrable fun w => Real.exp (c * ‖w‖ ^ 2) * ‖Φ w‖ ^ 2) (b : ℝ) :
    Integrable fun w => Real.exp (b * ‖w‖) * ‖Φ w‖ := by
  have h1 : Integrable fun w : Space d => Real.exp (-(c / 2) * ‖w‖ ^ 2) := by
    have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space d) (b := (c / 2 : ℝ))
      (by simpa using hc) 0 0
    refine this.norm.congr (.of_forall fun w => ?_)
    simp only [Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
  refine ((h1.const_mul (Real.exp (2 * b ^ 2 / c))).add h).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← Real.exp_add]
  have h2 : Real.exp (b * ‖w‖) = Real.exp (b * ‖w‖ - c / 2 * ‖w‖ ^ 2) * Real.exp (c / 2 * ‖w‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (c * ‖w‖ ^ 2) = Real.exp (c / 2 * ‖w‖ ^ 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h4 : Real.exp (b * ‖w‖ - c / 2 * ‖w‖ ^ 2) ^ 2 ≤
      Real.exp (2 * b ^ 2 / c + -(c / 2) * ‖w‖ ^ 2) := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have h5 : 2 * b ^ 2 / c + -(c / 2) * ‖w‖ ^ 2 - 2 * (b * ‖w‖ - c / 2 * ‖w‖ ^ 2) =
        (2 * b - c * ‖w‖) ^ 2 / (2 * c) := by field_simp; ring
    have h6 : 0 ≤ (2 * b - c * ‖w‖) ^ 2 / (2 * c) := by positivity
    push_cast; linarith
  rw [h2, h3, ← mul_pow, mul_assoc]
  nlinarith [sq_nonneg (Real.exp (b * ‖w‖ - c / 2 * ‖w‖ ^ 2) - Real.exp (c / 2 * ‖w‖ ^ 2) * ‖Φ w‖),
    sq_nonneg (Real.exp (b * ‖w‖ - c / 2 * ‖w‖ ^ 2)), sq_nonneg (Real.exp (c / 2 * ‖w‖ ^ 2) * ‖Φ w‖)]

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- An entire function vanishing on a real half line vanishes. -/
theorem eq_zero_of_real_halfline {f : ℂ → ℂ} (hf : Differentiable ℂ f) {T : ℝ}
    (h : ∀ t : ℝ, T < t → f t = 0) : f 0 = 0 := by
  have h1 : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have h2 : Tendsto (fun n : ℕ => ((T + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (T : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩
    · have h3 := (tendsto_const_nhds (x := T)).add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h3
      exact (Complex.continuous_ofReal.tendsto T).comp h3
    · have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
      linarith
  have h3 : ∃ᶠ z in 𝓝[≠] (T : ℂ), f z = 0 := h2.frequently (Frequently.of_forall fun n => by
    refine h _ ?_
    have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)
  exact h1.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ _) h3
    (Set.mem_univ 0)

/-- A function on the box whose Fourier transform on `ℝ^d` has Gaussian decay vanishes. -/
theorem eq_zero_of_gaussian_fourier (hd : 1 ≤ d) (g : H1 d L) {c : ℝ} (hc : 0 < c)
    (h : Integrable fun w => Real.exp (c * ‖w‖ ^ 2) * ‖𝓕 (ext0 g) w‖ ^ 2) : g = 0 := by
  have h1 := integrable_ext0 g
  have h2 : MemLp (ext0 g) 2 := memLp_ext0 (Lp.memLp g)
  set Φ := 𝓕 (ext0 g) with hΦ
  have hΦc : Continuous Φ := continuous_fourier_ext0 g
  have hexp := integrable_exp_mul_norm hΦc hc h
  have hΦi : Integrable Φ := by
    refine (integrable_norm_iff hΦc.aestronglyMeasurable).1 ?_
    simpa using hexp 0
  have hΦ2 : MemLp Φ 2 := h1.memLp_fourier_two h2
  -- the inverse transform represents `g`
  have hinv : 𝓕⁻ Φ =ᵐ[volume] ext0 g := by
    have e1 : (hΦ2.toLp Φ : Lp ℂ 2 (volume : Measure (Space d))) = 𝓕 (h2.toLp (ext0 g)) :=
      Lp.ext ((MemLp.coeFn_toLp hΦ2).trans (h1.coeFn_fourier_toLp h2).symm)
    have e2 := hΦi.coeFn_fourierInv_toLp hΦ2
    rw [e1, FourierTransform.fourierInv_fourier_eq] at e2
    exact e2.symm.trans (MemLp.coeFn_toLp h2)
  have hFc : Continuous (𝓕⁻ Φ) := by
    have e : 𝓕⁻ Φ = fun x => 𝓕 Φ (-x) := funext fun x => Real.fourierInv_eq_fourier_neg Φ x
    rw [e]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hΦi).comp continuous_neg
  have hF0 : 𝓕⁻ Φ = 0 := by
    let i₀ : Fin d := ⟨0, hd⟩
    set O : Set (Space d) := {y | L / 2 < y.ofLp i₀} with hO
    have hOo : IsOpen O := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous
    have hzero : Set.EqOn (𝓕⁻ Φ) 0 O := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hOo hFc.continuousOn continuousOn_const
      filter_upwards [ae_restrict_of_ae hinv, ae_restrict_mem hOo.measurableSet] with y hy hyO
      rw [hy, ext0, Set.indicator_of_notMem fun hy' => ?_]; · rfl
      have := (hy' i₀).2
      simp only [hO, Set.mem_ofPred_eq] at hyO
      linarith
    funext x
    set v : Space d := EuclideanSpace.single i₀ (1 : ℝ)
    have hq : Continuous fun w : Space d => 2 * Real.pi * ⟪w, v⟫_ℝ := by fun_prop
    have hh : Continuous fun w : Space d =>
        Complex.exp (((2 * Real.pi * ⟪w, x⟫_ℝ : ℝ) : ℂ) * Complex.I) * Φ w := by fun_prop
    have hent := differentiable_integral_exp (μ := (volume : Measure (Space d)))
      hh.aestronglyMeasurable hq.aestronglyMeasurable (fun b => by
        refine (hexp (|b| * (2 * Real.pi * ‖v‖))).mono' (by fun_prop : Continuous _).aestronglyMeasurable
          (.of_forall fun w => ?_)
        rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        refine (mul_le_mul_of_nonneg_right (le_abs_self b) (abs_nonneg _)).trans ?_
        rw [mul_assoc |b|]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        calc 2 * Real.pi * |⟪w, v⟫_ℝ| ≤ 2 * Real.pi * (‖w‖ * ‖v‖) := by
              gcongr; exact abs_real_inner_le_norm w v
          _ = 2 * Real.pi * ‖v‖ * ‖w‖ := by ring)
    have hval (t : ℝ) : ∫ w, Complex.exp (Complex.I * t * ((2 * Real.pi * ⟪w, v⟫_ℝ : ℝ) : ℂ)) *
        (Complex.exp (((2 * Real.pi * ⟪w, x⟫_ℝ : ℝ) : ℂ) * Complex.I) * Φ w) = 𝓕⁻ Φ (x + t • v) := by
      rw [Real.fourierInv_eq']
      refine integral_congr_ae (.of_forall fun w => ?_)
      simp only
      rw [← mul_assoc, ← Complex.exp_add, smul_eq_mul, inner_add_right, inner_smul_right]
      congr 2
      push_cast; ring
    have h0 := eq_zero_of_real_halfline hent (T := L / 2 - x.ofLp i₀) fun t ht => by
      rw [hval t]
      refine hzero ?_
      have hv : v.ofLp i₀ = 1 := by simp [v]
      simp only [hO, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv, mul_one]
      linarith
    have h00 := hval 0
    rw [Complex.ofReal_zero, h0, zero_smul, add_zero] at h00
    exact h00.symm
  have h3 : ‖g‖ ^ 2 = 0 := by
    rw [norm_sq_eq_integral_ext0]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hinv] with y hy
    rw [← hy, hF0]; simp
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)

/-- A density matrix with vanishing `γ` is concentrated on the vacuum. -/
theorem prob_eq_zero_of_oneParticle_eq_zero {Γ : DensityMatrix d L}
    (h : IsOneParticle Γ (0 : H1 d L →L[ℂ] H1 d L)) : Γ.prob {n | 1 ≤ n} = 0 := by
  obtain ⟨S, hS, hSS⟩ := exists_sqrt Γ.pos
  -- all annihilation operators of plane waves vanish on the range of `Γ^{1/2}`
  have h1 (k : Mode d) (Φ : Fock d L) : annihilation (pw L k) (S Φ) = 0 := by
    set a := annihilation (pw L k) with ha
    have e1 : ((a ∘L Γ.op ∘L a.adjoint).positiveTrace.toReal : ℂ) = 0 := by
      rw [← ev_adjoint_comp_self]
      exact (h (pw L k) (pw L k)).symm.trans (inner_zero_right _)
    have e2 : (a ∘L Γ.op ∘L a.adjoint).positiveTrace = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 (by exact_mod_cast e1)).resolve_right
        (conj_positiveTrace_ne_top Γ a)
    have e3 := (Γ.pos.conj_adjoint a).positiveTrace_eq_zero_iff.1 e2
    have e4 (x : Fock d L) : S (a.adjoint x) = 0 := by
      have e5 : ⟪S (a.adjoint x), S (a.adjoint x)⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hS, ContinuousLinearMap.adjoint_inner_left]
        have e6 : a (S (S (a.adjoint x))) = (a ∘L Γ.op ∘L a.adjoint) x := by rw [hSS]; rfl
        rw [e6, e3]; exact inner_zero_right _
      exact inner_self_eq_zero.1 e5
    refine ext_inner_right ℂ fun x => ?_
    rw [← ContinuousLinearMap.adjoint_inner_right, ← hS, ContinuousLinearMap.adjoint_inner_left, e4,
      inner_zero_right, inner_zero_left]
  -- hence the range of `Γ^{1/2}` is contained in the vacuum sector
  have h2 (Φ : Fock d L) (n : ℕ) (hn : 1 ≤ n) : S Φ n = 0 := by
    refine Subtype.ext (A.ext_coeff fun K => ?_)
    have e1 := coeff_occupation (K ⟨0, hn⟩) (S Φ) K
    have e2 : occupation L (K ⟨0, hn⟩) (S Φ) = 0 := by
      change (annihilation (pw L _)).adjoint (annihilation (pw L _) (S Φ)) = 0
      rw [h1, map_zero]
    rw [e2] at e1
    have e3 : coeff (((0 : Fock d L) n : sector d L n) : L2 d L n) K = 0 := A.coeff_zero K
    rw [e3] at e1
    refine ((mul_eq_zero.1 e1.symm).resolve_left ?_).trans (A.coeff_zero K).symm
    refine Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨⟨0, hn⟩, by simp⟩).ne'
  have h3 : sectorProj d L {n | 1 ≤ n} ∘L S = 0 := by
    refine ContinuousLinearMap.ext fun Φ => lp.ext (funext fun n => ?_)
    by_cases hn : 1 ≤ n
    · exact (A.sectorProj_apply_of_mem hn _).trans (h2 Φ n hn)
    · exact A.sectorProj_apply_of_notMem hn _
  have h4 : S ∘L sectorProj d L {n | 1 ≤ n} = 0 := by
    have hs : (sectorProj d L {n | 1 ≤ n}).adjoint = sectorProj d L {n | 1 ≤ n} :=
      (isSelfAdjoint_starProjection (sectorSet d L {n | 1 ≤ n})).adjoint_eq
    have := congrArg ContinuousLinearMap.adjoint h3
    rwa [ContinuousLinearMap.adjoint_comp, hs, hS, map_zero] at this
  rw [DensityMatrix.prob, hSS, ContinuousLinearMap.comp_assoc, h4, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.trace_zero, Complex.zero_re]

/-- The literal Gaussian integral is infinite unless the state is the vacuum. -/
theorem literal (hd : 1 ≤ d) (Γ : DensityMatrix d L) (h1 : 0 < Γ.prob {n | 1 ≤ n})
    (γ : H1 d L →L[ℂ] H1 d L) (hγ : IsOneParticle Γ γ) (u : Space d → H1 d L)
    (hu : ∀ p, (u p : Torus d L → ℂ) =ᵐ[volume] boxWave L p) {c : ℝ} (hc : 0 < c) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2) * (⟪u p, γ (u p)⟫_ℂ).re) = ∞ := by
  by_contra hfin
  obtain ⟨S, hS, rfl⟩ := exists_sqrt (oneParticle_isPositive hγ)
  have hS0 : S = 0 := by
    refine ContinuousLinearMap.ext fun f => eq_zero_of_gaussian_fourier hd (S f)
      (c := c * (2 * Real.pi) ^ 2) (by positivity) ?_
    have hc1 := continuous_fourier_ext0 (S f)
    have hc2 : Continuous fun w : Space d =>
        Real.exp (c * (2 * Real.pi) ^ 2 * ‖w‖ ^ 2) * ‖𝓕 (ext0 (S f)) w‖ ^ 2 := by fun_prop
    refine ⟨hc2.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun w => by positivity)]
    have e1 := lintegral_comp_smul_two_pi (d := d) (fun w => ENNReal.ofReal
      (Real.exp (c * (2 * Real.pi) ^ 2 * ‖w‖ ^ 2) * ‖𝓕 (ext0 (S f)) w‖ ^ 2))
      hc2.measurable.ennreal_ofReal
    have e2 : ∫⁻ p : Space d, ENNReal.ofReal (Real.exp (c * (2 * Real.pi) ^ 2 *
        ‖(2 * Real.pi)⁻¹ • p‖ ^ 2) * ‖𝓕 (ext0 (S f)) ((2 * Real.pi)⁻¹ • p)‖ ^ 2) < ∞ := by
      refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (a := ENNReal.ofReal (‖f‖ ^ 2))
        ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hfin))
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun p => ?_
      rw [← ENNReal.ofReal_mul (by positivity), re_inner_sq hS, ← inner_boxWave (hu p), norm_smul]
      refine ENNReal.ofReal_le_ofReal ?_
      have e3 : ‖⟪u p, S f⟫_ℂ‖ ≤ ‖S (u p)‖ * ‖f‖ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hS]
        exact norm_inner_le_norm _ _
      have e4 : c * (2 * Real.pi) ^ 2 * (‖(2 * Real.pi)⁻¹‖ * ‖p‖) ^ 2 = c * ‖p‖ ^ 2 := by
        rw [Real.norm_of_nonneg (by positivity)]; field_simp
      rw [e4, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← mul_pow, mul_comm ‖f‖]
      exact pow_le_pow_left₀ (norm_nonneg _) e3 2
    rw [e1] at e2
    exact lt_top_iff_ne_top.2 (ENNReal.lt_top_of_mul_ne_top_right e2.ne
      (ENNReal.ofReal_pos.2 (by positivity)).ne').ne
  subst hS0
  have hγ0 : (0 : H1 d L →L[ℂ] H1 d L) ∘L (0 : H1 d L →L[ℂ] H1 d L) = 0 := ContinuousLinearMap.comp_zero _
  rw [hγ0] at hγ
  exact h1.ne' (prob_eq_zero_of_oneParticle_eq_zero hγ)

end NYMomentum.I

end
