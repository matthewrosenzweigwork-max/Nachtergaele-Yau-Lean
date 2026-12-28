module

public import NYMomentum.Lib.I.Polar
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Smooth quotients of real analytic functions (tex 2627-2632)

If `A = E z` with `A, E` real analytic, `E ≢ 0` and `z` smooth, then `z` is real analytic. The
homogeneous Taylor polynomials of `z` satisfy a recursion which bounds them geometrically on a ball of
directions; by polarization the Taylor series of `z` converges, and its sum is `z` because
`{E ≠ 0}` is dense.
-/

open Filter Topology Finset
open scoped ContDiff

public section

namespace NYMomentum.I

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The homogeneous Taylor polynomials. -/
@[expose] noncomputable def homT (f : V → ℂ) (x : V) (n : ℕ) (y : V) : ℂ :=
  ((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℝ n f x fun _ => y

/-- The homogeneous Taylor polynomials along a line. -/
theorem homT_eq {f : V → ℂ} (hf : ContDiff ℝ ∞ f) (x : V) (n : ℕ) (y : V) :
    homT f x n y = ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun t : ℝ => f (x + t • y)) 0 := by
  let ℓ : ℝ →L[ℝ] V := ContinuousLinearMap.toSpanSingleton ℝ y
  have h1 : ContDiff ℝ ∞ fun z => f (x + z) := hf.comp (contDiff_const.add contDiff_id)
  have h2 := ℓ.iteratedFDeriv_comp_right h1 0 (i := n) (by exact_mod_cast le_top)
  rw [homT, iteratedDeriv_eq_iteratedFDeriv]
  change _ = _ * (iteratedFDeriv ℝ n ((fun z => f (x + z)) ∘ ℓ) 0) fun _ => 1
  rw [h2, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero,
    iteratedFDeriv_comp_add_left, add_zero]
  simp [ℓ]

/-- Leibniz rule for the homogeneous Taylor polynomials. -/
theorem homT_mul {f g : V → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : V) (n : ℕ) (y : V) :
    homT (f * g) x n y = ∑ i ∈ range (n + 1), homT f x i y * homT g x (n - i) y := by
  have hl : ContDiff ℝ ∞ fun t : ℝ => x + t • y :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have h1 := (hf.comp hl).contDiffAt (x := (0 : ℝ)) |>.of_le (m := n) (by exact_mod_cast le_top)
  have h2 := (hg.comp hl).contDiffAt (x := (0 : ℝ)) |>.of_le (m := n) (by exact_mod_cast le_top)
  refine (homT_eq (hf.mul hg) x n y).trans ?_
  refine (congrArg _ (iteratedDeriv_mul h1 h2)).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [homT_eq hf, homT_eq hg]
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have h3 : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have a1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have a2 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have a3 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h4 : ((n.factorial : ℂ))⁻¹ * (n.choose i : ℂ) =
      ((i.factorial : ℂ))⁻¹ * (((n - i).factorial : ℂ))⁻¹ := by
    rw [← h3]
    have : (n.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
    field_simp
  change _ * (_ * iteratedDeriv i (fun t : ℝ => f (x + t • y)) 0 *
    iteratedDeriv (n - i) (fun t : ℝ => g (x + t • y)) 0) = _
  linear_combination (iteratedDeriv i (fun t : ℝ => f (x + t • y)) 0 *
    iteratedDeriv (n - i) (fun t : ℝ => g (x + t • y)) 0) * h4

/-- Homogeneity. -/
theorem homT_smul (f : V → ℂ) (x : V) (n : ℕ) (c : ℝ) (y : V) :
    homT f x n (c • y) = (c : ℂ) ^ n * homT f x n y := by
  rw [homT, homT, ContinuousMultilinearMap.map_smul_univ _ (fun _ => c) fun _ => y]
  simp only [prod_const, card_univ, Fintype.card_fin, Complex.real_smul, Complex.ofReal_pow]
  ring

/-- Continuity of the homogeneous Taylor polynomials. -/
theorem continuous_homT (f : V → ℂ) (x : V) (n : ℕ) : Continuous (homT f x n) :=
  continuous_const.mul ((iteratedFDeriv ℝ n f x).cont.comp (continuous_pi fun _ => continuous_id))

/-- Geometric bounds and convergence for analytic functions. -/
theorem homT_analytic {f : V → ℂ} {x : V} (hf : AnalyticAt ℝ f x) :
    ∃ M ρ : ℝ, 0 < M ∧ 1 ≤ ρ ∧ (∀ n y, ‖homT f x n y‖ ≤ M * (ρ * ‖y‖) ^ n) ∧
      ∀ᶠ y in 𝓝 (0 : V), HasSum (fun n => homT f x n y) (f (x + y)) := by
  obtain ⟨p, r, hp⟩ := hf
  have e (n : ℕ) (y : V) : homT f x n y = p n fun _ => y := by
    rw [homT, ← hp.factorial_smul y n, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul]
  obtain ⟨r', hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (hp.r_pos.trans_le hp.r_le)
  obtain ⟨M, hM, hb⟩ := p.norm_mul_pow_le_of_lt_radius hr
  have hr0' : (0 : ℝ) < r' := by exact_mod_cast hr0
  refine ⟨M, max 1 (r' : ℝ)⁻¹, hM, le_max_left _ _, fun n y => ?_, ?_⟩
  · rw [e]
    have h1 : ‖p n‖ ≤ M * ((r' : ℝ)⁻¹) ^ n := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact hb n
    calc ‖p n fun _ => y‖ ≤ ‖p n‖ * ‖y‖ ^ n := by
          simpa using (p n).le_opNorm fun _ => y
      _ ≤ M * ((r' : ℝ)⁻¹) ^ n * ‖y‖ ^ n := by gcongr
      _ ≤ M * (max 1 (r' : ℝ)⁻¹) ^ n * ‖y‖ ^ n := by gcongr; exact le_max_right _ _
      _ = _ := by rw [mul_pow]; ring
  · filter_upwards [Metric.eball_mem_nhds (0 : V) hp.r_pos] with y hy
    simp only [e]
    exact hp.hasSum hy

/-- The recursion bounds the homogeneous polynomials of the quotient. -/
theorem quotient_bound {a e z : ℕ → ℂ} {m : ℕ} {M ρ δ : ℝ} (hM : 0 < M) (hρ : 1 ≤ ρ) (hδ : 0 < δ)
    (ha : ∀ n, ‖a n‖ ≤ M * ρ ^ n) (he : ∀ n, ‖e n‖ ≤ M * ρ ^ n) (hem : δ ≤ ‖e m‖)
    (he0 : ∀ k < m, e k = 0) (h : ∀ n, a n = ∑ i ∈ range (n + 1), z i * e (n - i)) (n : ℕ) :
    ‖z n‖ ≤ 2 * M * ρ ^ m / δ * (ρ * (1 + 2 * M * ρ ^ m / δ)) ^ n := by
  set C := 2 * M * ρ ^ m / δ with hC
  set q := 1 + C with hq
  have hρ0 : 0 < ρ := by linarith
  have hC0 : 0 < C := by positivity
  have hCδ : C * δ = 2 * M * ρ ^ m := by rw [hC]; field_simp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 : z n * e m = a (n + m) - ∑ i ∈ range n, z i * e (n + m - i) := by
      have h2 := h (n + m)
      have h3 : range (n + 1) ⊆ range (n + m + 1) := range_subset_range.2 (by omega)
      rw [← sum_subset h3, sum_range_succ, Nat.add_sub_cancel_left] at h2
      · rw [h2]; ring
      · intro i hi hi'
        rw [mem_range] at hi hi'
        rw [he0 _ (by omega), mul_zero]
    have h4 : ‖∑ i ∈ range n, z i * e (n + m - i)‖ ≤ M * ρ ^ (n + m) * (q ^ n - 1) := by
      refine (norm_sum_le _ _).trans ?_
      have h5 : ∑ i ∈ range n, ‖z i * e (n + m - i)‖ ≤
          ∑ i ∈ range n, C * M * ρ ^ (n + m) * q ^ i := by
        refine sum_le_sum fun i hi => ?_
        have hi' := mem_range.1 hi
        rw [norm_mul]
        refine (mul_le_mul (ih i hi') (he _) (norm_nonneg _) (by positivity)).trans_eq ?_
        have : ρ ^ (n + m) = ρ ^ i * ρ ^ (n + m - i) := by rw [← pow_add]; congr 1; omega
        rw [this, mul_pow]; ring
      refine h5.trans_eq ?_
      rw [← mul_sum, geom_sum_eq (by rw [hq]; linarith), hq]
      have : (1 + C - 1) = C := by ring
      rw [this]
      field_simp
    have h6 : ‖z n‖ * δ ≤ M * ρ ^ (n + m) * q ^ n := by
      calc ‖z n‖ * δ ≤ ‖z n‖ * ‖e m‖ := by gcongr
        _ = ‖a (n + m) - ∑ i ∈ range n, z i * e (n + m - i)‖ := by rw [← h1, norm_mul]
        _ ≤ M * ρ ^ (n + m) + M * ρ ^ (n + m) * (q ^ n - 1) :=
          (norm_sub_le _ _).trans (add_le_add (ha _) h4)
        _ = _ := by ring
    refine le_of_mul_le_mul_right (h6.trans ?_) hδ
    have h7 : C * (ρ * q) ^ n * δ = 2 * (M * ρ ^ (n + m) * q ^ n) := by
      rw [mul_right_comm, hCδ, pow_add, mul_pow]; ring
    rw [h7]
    have : 0 ≤ M * ρ ^ (n + m) * q ^ n := by positivity
    linarith

/-- `(n+1)^n ≤ e^{n+1} n!`. -/
theorem succ_pow_le (n : ℕ) : ((n : ℝ) + 1) ^ n ≤ Real.exp 1 * Real.exp 1 ^ n * n.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ) + 1) (by positivity) n
  rw [div_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  rw [Real.exp_add, ← Real.exp_natCast_mul, mul_one, mul_comm (Real.exp 1)]

/-- A series with geometrically bounded diagonals on a ball has positive radius of convergence. -/
theorem exists_series {f : V → ℂ} {x v : V} {s C σ : ℝ} (hs : 0 < s) (hC : 0 < C) (hσ : 0 < σ)
    (h : ∀ n y, ‖y - v‖ < s → ‖homT f x n y‖ ≤ C * σ ^ n) :
    ∃ g : V → ℂ, AnalyticAt ℝ g x ∧ (∀ n y, homT g x n y = homT f x n y) := by
  let p : FormalMultilinearSeries ℝ V ℂ := fun n =>
    (((n.factorial : ℝ))⁻¹ ^ 2) • symm (iteratedFDeriv ℝ n f x)
  have hp (n : ℕ) (y : V) : (p n fun _ => y) = homT f x n y := by
    have a1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    change (((n.factorial : ℝ))⁻¹ ^ 2) • (symm (iteratedFDeriv ℝ n f x) fun _ => y) = _
    rw [symm_diag, homT, Complex.real_smul]
    push_cast
    field_simp
  have hb (n : ℕ) : ‖p n‖ ≤ C * Real.exp 1 * (2 * Real.exp 1 * σ / s) ^ n := by
    have hf0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have h1 : ‖symm (iteratedFDeriv ℝ n f x)‖ ≤
        2 ^ n * ((n + 1) / s) ^ n * (n.factorial * (C * σ ^ n)) := by
      refine norm_symm_le (x := v) _ hs (by positivity) fun y hy => ?_
      have h2 := h n y hy
      rw [homT, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hf0] at h2
      exact h2
    change ‖(((n.factorial : ℝ))⁻¹ ^ 2) • symm (iteratedFDeriv ℝ n f x)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((n.factorial : ℝ))⁻¹ ^ 2 * ‖symm (iteratedFDeriv ℝ n f x)‖
        ≤ ((n.factorial : ℝ))⁻¹ ^ 2 * (2 ^ n * ((n + 1) / s) ^ n * (n.factorial * (C * σ ^ n))) := by
          gcongr
      _ = ((n.factorial : ℝ))⁻¹ * (2 ^ n * C * σ ^ n / s ^ n) * ((n : ℝ) + 1) ^ n := by
          rw [div_pow]; field_simp
      _ ≤ ((n.factorial : ℝ))⁻¹ * (2 ^ n * C * σ ^ n / s ^ n) *
          (Real.exp 1 * Real.exp 1 ^ n * n.factorial) := by gcongr; exact succ_pow_le n
      _ = _ := by rw [div_pow, mul_pow, mul_pow]; field_simp
  have hK : 0 < 2 * Real.exp 1 * σ / s := by positivity
  let r : NNReal := ⟨(2 * Real.exp 1 * σ / s)⁻¹, by positivity⟩
  have hr : (r : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound (C * Real.exp 1) fun n => ?_
    change ‖p n‖ * ((2 * Real.exp 1 * σ / s)⁻¹) ^ n ≤ _
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact hb n
  have hr0 : (0 : ENNReal) < r := by
    have : (0 : NNReal) < r := by
      rw [← NNReal.coe_pos]; exact inv_pos.2 hK
    exact_mod_cast this
  have h1 := (p.hasFPowerSeriesOnBall (hr0.trans_le hr)).comp_sub x
  rw [zero_add] at h1
  refine ⟨fun y => p.sum (y - x), ⟨p, _, h1⟩, fun n y => ?_⟩
  rw [homT, ← h1.factorial_smul y n, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul, hp]

/-- **Smooth quotients of analytic functions are analytic.** -/
theorem analyticAt_of_mul {A E z : V → ℂ} (hA : AnalyticOnNhd ℝ A Set.univ)
    (hE : AnalyticOnNhd ℝ E Set.univ) (hz : ContDiff ℝ ∞ z) (h : ∀ x, z x * E x = A x)
    (hE0 : ∃ x, E x ≠ 0) (x : V) : AnalyticAt ℝ z x := by
  have cE : ContDiff ℝ ∞ E := (contDiffOn_univ.1 (hE.contDiffOn uniqueDiffOn_univ))
  have hAz : A = z * E := funext fun x => (h x).symm
  obtain ⟨M₁, ρ₁, hM₁, hρ₁, bA, sA⟩ := homT_analytic (hA x trivial)
  obtain ⟨M₂, ρ₂, hM₂, hρ₂, bE, sE⟩ := homT_analytic (hE x trivial)
  -- the lowest homogeneous part of `E`
  have hne : ∃ n, ∃ y, homT E x n y ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨w, hw⟩ := hE0
    refine hw (congrFun (hE.eq_of_eventuallyEq analyticOnNhd_const (z₀ := x) (g := fun _ => 0) ?_) w)
    have h1 : ∀ᶠ y in 𝓝 (0 : V), E (x + y) = 0 := by
      filter_upwards [sE] with y hy
      simp only [hc] at hy
      exact hy.unique hasSum_zero
    have h2 : Tendsto (fun w => w - x) (𝓝 x) (𝓝 0) := by
      have := (continuous_sub_right x).tendsto x
      rwa [sub_self] at this
    filter_upwards [h2.eventually h1] with y hy
    rwa [add_sub_cancel] at hy
  classical
  let m := Nat.find hne
  obtain ⟨v₀, hv₀⟩ : ∃ y, homT E x m y ≠ 0 := Nat.find_spec hne
  have hm (k : ℕ) (hk : k < m) (y : V) : homT E x k y = 0 := by
    have := Nat.find_min hne hk
    push Not at this
    exact this y
  -- a ball of directions
  let δ := ‖homT E x m v₀‖ / 2
  have hδ : 0 < δ := half_pos (norm_pos_iff.2 hv₀)
  obtain ⟨s, hs, hball⟩ : ∃ s > 0, ∀ y, ‖y - v₀‖ < s → δ ≤ ‖homT E x m y‖ ∧ ‖y‖ ≤ ‖v₀‖ + 1 := by
    have h1 : ∀ᶠ y in 𝓝 v₀, δ < ‖homT E x m y‖ :=
      ((continuous_homT E x m).norm.tendsto v₀).eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hv₀)))
    have h2 : ∀ᶠ y in 𝓝 v₀, ‖y‖ < ‖v₀‖ + 1 :=
      (continuous_norm.tendsto v₀).eventually (gt_mem_nhds (by linarith))
    obtain ⟨s, hs, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    refine ⟨s, hs, fun y hy => ?_⟩
    have := h3 (y := y) (by rwa [dist_eq_norm])
    exact ⟨this.1.le, this.2.le⟩
  -- the bound of the parts of `z`
  let M := max M₁ M₂
  let ρ := max ρ₁ ρ₂ * (‖v₀‖ + 1)
  have hM : 0 < M := lt_max_of_lt_left hM₁
  have hv1 : 1 ≤ ‖v₀‖ + 1 := by linarith [norm_nonneg v₀]
  have hρ : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le (hρ₁.trans (le_max_left _ _)) hv1
  have hbd (n : ℕ) (y : V) (hy : ‖y - v₀‖ < s) := by
    obtain ⟨h1, h2⟩ := hball y hy
    exact quotient_bound (a := fun n => homT A x n y) (e := fun n => homT E x n y)
      (z := fun n => homT z x n y) (m := m) hM hρ hδ
      (fun n => (bA n y).trans (by
        have : 0 ≤ ρ₁ := by linarith
        dsimp only [M, ρ]
        gcongr
        · exact le_max_left _ _
        · exact le_max_left _ _))
      (fun n => (bE n y).trans (by
        have : 0 ≤ ρ₂ := by linarith
        dsimp only [M, ρ]
        gcongr
        · exact le_max_right _ _
        · exact le_max_right _ _))
      h1 (fun k hk => hm k hk y) (fun n => by
        rw [hAz]
        exact homT_mul hz cE x n y) n
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨g, hg, hgz⟩ := exists_series (f := z) (x := x) (v := v₀) hs (by positivity) (by positivity)
    hbd
  -- `g E = A` near `x`
  obtain ⟨M₃, ρ₃, hM₃, hρ₃, bg, sg⟩ := homT_analytic hg
  have hsmall (ρ' : ℝ) (hρ' : 1 ≤ ρ') : ∀ᶠ y in 𝓝 (0 : V), ρ' * ‖y‖ < 1 := by
    have h1 : Tendsto (fun y : V => ρ' * ‖y‖) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun y : V => ρ' * ‖y‖ := continuous_const.mul continuous_norm
      have h2 := hc.tendsto 0
      rwa [norm_zero, mul_zero] at h2
    exact h1.eventually (gt_mem_nhds one_pos)
  have hsum {f : V → ℂ} {M' ρ' : ℝ} (hρ' : 1 ≤ ρ') {y : V} (hy : ρ' * ‖y‖ < 1)
      (hb : ∀ n y, ‖homT f x n y‖ ≤ M' * (ρ' * ‖y‖) ^ n) : Summable fun n => ‖homT f x n y‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n y)
      ((summable_geometric_of_lt_one (by positivity) hy).mul_left _)
  have h1 : ∀ᶠ y in 𝓝 (0 : V), g (x + y) * E (x + y) = z (x + y) * E (x + y) := by
    filter_upwards [sA, sE, sg, hsmall ρ₂ hρ₂, hsmall ρ₃ hρ₃] with y hA' hE' hg' y2 y3
    rw [h, ← hA'.tsum_eq, ← hE'.tsum_eq, ← hg'.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hsum hρ₃ y3 bg) (hsum hρ₂ y2 bE)]
    refine tsum_congr fun n => ?_
    simp only [hgz]
    rw [hAz]
    exact (homT_mul hz cE x n y).symm
  have h2 : ∀ᶠ y in 𝓝 x, g y * E y = z y * E y := by
    have h2 : Tendsto (fun w => w - x) (𝓝 x) (𝓝 0) := by
      have := (continuous_sub_right x).tendsto x
      rwa [sub_self] at this
    filter_upwards [h2.eventually h1] with y hy
    rwa [add_sub_cancel] at hy
  -- density of `{E ≠ 0}`
  have hdense : Dense {y | E y ≠ 0} := by
    have he : {y | E y ≠ 0} = {y | E y = 0}ᶜ := rfl
    rw [he, ← interior_eq_empty_iff_dense_compl]
    by_contra hc
    obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.1 hc
    obtain ⟨u, hu⟩ := hE0
    refine hu (congrFun (hE.eq_of_eventuallyEq analyticOnNhd_const (z₀ := w) (g := fun _ => 0) ?_) u)
    exact mem_interior_iff_mem_nhds.1 hw
  have h3 : ∀ᶠ y in 𝓝 x, g y = z y := by
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (h2.and hg.eventually_continuousAt)
    filter_upwards [hUo.mem_nhds hxU] with y hy
    by_contra hyz
    have h4 : ∀ᶠ w in 𝓝 y, g w ≠ z w :=
      ((hU y hy).2.ne_iff_eventually_ne hz.continuous.continuousAt).1 hyz
    obtain ⟨w, hw1, hw2⟩ := (hdense.inter_nhds_nonempty (h4.and (hUo.mem_nhds hy)))
    exact hw2.1 (mul_right_cancel₀ hw1 (hU w hw2.2).1)
  exact hg.congr h3

end NYMomentum.I

end
