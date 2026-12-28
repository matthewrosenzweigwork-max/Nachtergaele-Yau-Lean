module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Square summable solutions of a three term recurrence with quadratic coefficients

`(k² j² - E) c_j = -(v/2) (c_{j-1} + c_{j+1})`: a nonzero square summable solution decays exactly
like `(j!)⁻²` up to geometric factors (2703-2732).
-/

open Filter Topology

public section

namespace NYMomentum.J

/-- A solution of the recurrence which vanishes at two consecutive sites vanishes identically. -/
theorem eq_zero_of_two_zeros {c : ℕ → ℂ} {D : ℕ → ℝ}
    (hr : ∀ j, 1 ≤ j → ‖c (j - 1) + c (j + 1)‖ = D j * ‖c j‖) {m : ℕ} (h0 : c m = 0)
    (h1 : c (m + 1) = 0) : c = 0 := by
  have back : ∀ n, c n = 0 → c (n + 1) = 0 → c 0 = 0 ∧ c 1 = 0 := by
    intro n
    induction n with
    | zero => exact fun a b => ⟨a, b⟩
    | succ n ih =>
      intro a b
      have h := hr (n + 1) (Nat.le_add_left 1 n)
      rw [a, b, norm_zero, mul_zero, add_zero, norm_eq_zero] at h
      exact ih (by simpa using h) a
  obtain ⟨z0, z1⟩ := back m h0 h1
  have fwd : ∀ n, c n = 0 ∧ c (n + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨z0, z1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := hr (n + 1) (Nat.le_add_left 1 n)
      rw [ih.2, norm_zero, mul_zero, norm_eq_zero, Nat.add_sub_cancel, ih.1, zero_add] at h
      exact h
  exact funext fun n => (fwd n).1

/-- The two sided ratio estimate for a decaying solution. -/
theorem exists_ratio_bounds {c : ℕ → ℂ} {D : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    (hlim : Tendsto (fun j => ‖c j‖) atTop (𝓝 0))
    (hr : ∀ j, 1 ≤ j → ‖c (j - 1) + c (j + 1)‖ = D j * ‖c j‖)
    (hD : ∀ᶠ j : ℕ in atTop, a * (j : ℝ) ^ 2 ≤ D j ∧ D j ≤ 3 * a * (j : ℝ) ^ 2) :
    ∃ J : ℕ, (∀ j, J ≤ j → c j ≠ 0) ∧ ∀ j, J < j →
      a / 2 * (j : ℝ) ^ 2 * ‖c j‖ ≤ ‖c (j - 1)‖ ∧
        ‖c (j - 1)‖ ≤ 6 * a * (j : ℝ) ^ 2 * ‖c j‖ := by
  have h4 : ∀ᶠ j : ℕ in atTop, 4 ≤ a * (j : ℝ) ^ 2 := by
    have h : Tendsto (fun j : ℕ => a * (j : ℝ) ^ 2) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
    exact h.eventually_ge_atTop 4
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hD.and (h4.and (eventually_ge_atTop 1)))
  have mono : ∀ j, J ≤ j → ‖c (j + 1)‖ ≤ ‖c j‖ := by
    intro j hj
    by_contra hlt
    rw [not_le] at hlt
    have grow : ∀ n, j ≤ n → ‖c n‖ < ‖c (n + 1)‖ ∧ ‖c (j + 1)‖ ≤ ‖c (n + 1)‖ := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact ⟨hlt, le_rfl⟩
      | succ n hn ih =>
        obtain ⟨⟨hD1, -⟩, hD4, -⟩ := hJ (n + 1) (by omega)
        have h1 := hr (n + 1) (Nat.le_add_left 1 n)
        rw [Nat.add_sub_cancel] at h1
        have h2 := norm_add_le (c n) (c (n + 1 + 1))
        have h3 := mul_le_mul_of_nonneg_right (hD4.trans hD1) (norm_nonneg (c (n + 1)))
        have h5 := ih.1
        have h6 := norm_nonneg (c n)
        exact ⟨by linarith, ih.2.trans (by linarith)⟩
    have h : ‖c (j + 1)‖ ≤ 0 := by
      refine ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).2 hlim) ?_
      filter_upwards [eventually_ge_atTop j] with n hn
      exact (grow n hn).2
    linarith [norm_nonneg (c j)]
  have nz : ∀ j, J ≤ j → c j ≠ 0 := by
    intro j hj h
    have h1 : c (j + 1) = 0 := by
      have := mono j hj
      rwa [h, norm_zero, norm_le_zero_iff] at this
    exact hc (eq_zero_of_two_zeros hr h h1)
  refine ⟨J, nz, fun j hj => ?_⟩
  obtain ⟨⟨hD1, hD2⟩, hD4, h1j⟩ := hJ j hj.le
  have h1 := hr j h1j
  have hm := mono j hj.le
  have hn := norm_nonneg (c j)
  constructor
  · have h2 : ‖c (j - 1) + c (j + 1)‖ ≤ ‖c (j - 1)‖ + ‖c (j + 1)‖ := norm_add_le _ _
    have h3 : a / 2 * (j : ℝ) ^ 2 + 1 ≤ D j := by linarith
    have h5 := mul_le_mul_of_nonneg_right h3 hn
    linarith
  · have h2 : ‖c (j - 1)‖ ≤ ‖c (j - 1) + c (j + 1)‖ + ‖c (j + 1)‖ := by
      simpa using norm_sub_le (c (j - 1) + c (j + 1)) (c (j + 1))
    have h3 : D j + 1 ≤ 6 * a * (j : ℝ) ^ 2 := by linarith
    have h5 := mul_le_mul_of_nonneg_right h3 hn
    linarith

/-- Decay like `(j!)⁻²` up to geometric factors. -/
theorem exists_factorial_bounds {c : ℕ → ℂ} {D : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    (hlim : Tendsto (fun j => ‖c j‖) atTop (𝓝 0))
    (hr : ∀ j, 1 ≤ j → ‖c (j - 1) + c (j + 1)‖ = D j * ‖c j‖)
    (hD : ∀ᶠ j : ℕ in atTop, a * (j : ℝ) ^ 2 ≤ D j ∧ D j ≤ 3 * a * (j : ℝ) ^ 2) :
    ∃ A > 1, ∀ᶠ j : ℕ in atTop, A⁻¹ ^ j / (j.factorial : ℝ) ^ 2 ≤ ‖c j‖ ∧
      ‖c j‖ ≤ A ^ j / (j.factorial : ℝ) ^ 2 := by
  obtain ⟨J, nz, hJ⟩ := exists_ratio_bounds ha hc hlim hr hD
  set w : ℕ → ℝ := fun j => ‖c j‖ * (j.factorial : ℝ) ^ 2 with hw
  set M : ℝ := max (max (a / 2)⁻¹ (6 * a)) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := one_pos.trans_le hM1
  have hMa : (a / 2)⁻¹ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMb : 6 * a ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hwJ : 0 < w J := by
    have := norm_pos_iff.2 (nz J le_rfl)
    positivity
  have hw0 : ∀ j, 0 ≤ w j := fun j => by positivity
  have hstep : ∀ n, J ≤ n → w (n + 1) ≤ M * w n ∧ w n ≤ M * w (n + 1) := by
    intro n hn
    obtain ⟨h1, h2⟩ := hJ (n + 1) (Nat.lt_succ_of_le hn)
    rw [Nat.add_sub_cancel] at h1 h2
    have hf : (((n + 1).factorial : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 * (n.factorial : ℝ) ^ 2 := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
    have e : w (n + 1) = (((n + 1 : ℕ) : ℝ) ^ 2 * ‖c (n + 1)‖) * (n.factorial : ℝ) ^ 2 := by
      simp only [hw, hf]
      ring
    have hF : 0 ≤ (n.factorial : ℝ) ^ 2 := sq_nonneg _
    have hX : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * ‖c (n + 1)‖ := by positivity
    constructor
    · have h3 : ((n + 1 : ℕ) : ℝ) ^ 2 * ‖c (n + 1)‖ ≤ M * ‖c n‖ := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hMa (norm_nonneg _))
        rw [le_inv_mul_iff₀ (half_pos ha)]
        linarith
      rw [e]
      exact (mul_le_mul_of_nonneg_right h3 hF).trans_eq (by simp only [hw]; ring)
    · have h3 : ‖c n‖ ≤ M * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖c (n + 1)‖) :=
        le_trans (by linarith) (mul_le_mul_of_nonneg_right hMb hX)
      rw [e]
      exact (mul_le_mul_of_nonneg_right h3 hF).trans_eq (by ring)
  have hbd : ∀ n, J ≤ n → w n ≤ w J * M ^ n ∧ w J ≤ M ^ n * w n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨le_mul_of_one_le_right hwJ.le (one_le_pow₀ hM1),
        le_mul_of_one_le_left hwJ.le (one_le_pow₀ hM1)⟩
    | succ n hn ih =>
      obtain ⟨h1, h2⟩ := hstep n hn
      constructor
      · calc w (n + 1) ≤ M * w n := h1
          _ ≤ M * (w J * M ^ n) := mul_le_mul_of_nonneg_left ih.1 hM0.le
          _ = w J * M ^ (n + 1) := by ring
      · calc w J ≤ M ^ n * w n := ih.2
          _ ≤ M ^ n * (M * w (n + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = M ^ (n + 1) * w (n + 1) := by ring
  set K : ℝ := max (max (w J) (w J)⁻¹) 2 with hK
  have hK2 : 2 ≤ K := le_max_right _ _
  have hK1 : 1 ≤ K := one_le_two.trans hK2
  have hKw : w J ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKi : (w J)⁻¹ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hA1 : 1 < M * K := by
    have h := mul_le_mul hM1 hK2 (by norm_num) hM0.le
    linarith
  refine ⟨M * K, hA1, ?_⟩
  filter_upwards [eventually_ge_atTop J, eventually_ge_atTop 1] with j hj h1j
  obtain ⟨h1, h2⟩ := hbd j hj
  have hf : 0 < (j.factorial : ℝ) ^ 2 := by positivity
  have hKj : K ≤ K ^ j := le_self_pow₀ hK1 (by omega)
  have hMj : 0 < M ^ j := pow_pos hM0 j
  have hAj : 0 < (M * K) ^ j := pow_pos (one_pos.trans hA1) j
  constructor
  · rw [div_le_iff₀ hf, inv_pow]
    change ((M * K) ^ j)⁻¹ ≤ w j
    rw [inv_le_iff_one_le_mul₀ hAj]
    have h3 : 1 ≤ K * w J := by
      have h := mul_le_mul_of_nonneg_right hKi hwJ.le
      rwa [inv_mul_cancel₀ hwJ.ne'] at h
    calc (1 : ℝ) ≤ K * w J := h3
      _ ≤ K ^ j * (M ^ j * w j) := mul_le_mul hKj h2 hwJ.le (by positivity)
      _ = w j * (M * K) ^ j := by rw [mul_pow]; ring
  · rw [le_div_iff₀ hf]
    change w j ≤ (M * K) ^ j
    calc w j ≤ w J * M ^ j := h1
      _ ≤ K ^ j * M ^ j := mul_le_mul_of_nonneg_right (hKw.trans hKj) hMj.le
      _ = (M * K) ^ j := by rw [mul_pow, mul_comm]

/-- Every exponential moment of a sequence with factorial decay is finite. -/
theorem summable_exp_mul_sq {c : ℕ → ℂ} {A : ℝ} (hA : 0 < A)
    (h : ∀ᶠ j : ℕ in atTop, ‖c j‖ ≤ A ^ j / (j.factorial : ℝ) ^ 2) (a : ℝ) :
    Summable fun j : ℕ => Real.exp (a * j) * ‖c j‖ ^ 2 := by
  refine Summable.of_norm_bounded_eventually_nat
    (Real.summable_pow_div_factorial (Real.exp a * A ^ 2)) ?_
  filter_upwards [h] with j hj
  have hf : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  have hf0 : (0 : ℝ) < (j.factorial : ℝ) := one_pos.trans_le hf
  have h2 : ‖c j‖ ^ 2 ≤ (A ^ 2) ^ j / (j.factorial : ℝ) := by
    calc ‖c j‖ ^ 2 ≤ (A ^ j / (j.factorial : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hj 2
      _ = (A ^ 2) ^ j / (j.factorial : ℝ) ^ 4 := by
          rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j 2]
      _ ≤ (A ^ 2) ^ j / (j.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hf0 (le_self_pow₀ hf (by norm_num))
  rw [Real.norm_of_nonneg (by positivity), mul_pow, ← Real.exp_natCast_mul, mul_comm (j : ℝ) a,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

/-- Every Gaussian moment of a sequence with at most factorial decay is infinite. -/
theorem not_summable_exp_sq_mul_sq {c : ℕ → ℂ} {A : ℝ} (hA : 0 < A)
    (h : ∀ᶠ j : ℕ in atTop, A⁻¹ ^ j / (j.factorial : ℝ) ^ 2 ≤ ‖c j‖) {b : ℝ} (hb : 0 < b) :
    ¬ Summable fun j : ℕ => Real.exp (b * j ^ 2) * ‖c j‖ ^ 2 := by
  intro hs
  have h0 := hs.tendsto_atTop_zero.eventually_lt_const one_pos
  have hlog : ∀ᶠ j : ℕ in atTop, ‖Real.log j‖ ≤ b / 8 * ‖(j : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.def (by positivity))
  have hlin : ∀ᶠ j : ℕ in atTop, 2 * Real.log A ≤ b / 2 * j :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hb)).eventually_ge_atTop _
  obtain ⟨j, hj0, hj, hl, hm, h1⟩ :=
    (h0.and (h.and (hlog.and (hlin.and (eventually_ge_atTop 1))))).exists
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have hjp : (0 : ℝ) < j := one_pos.trans_le hj1
  have hf0 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  rw [Real.norm_of_nonneg (Real.log_nonneg hj1), Real.norm_of_nonneg hjp.le] at hl
  have hfj : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast j.factorial_le_pow
  have hlow : (A ^ j * ((j : ℝ) ^ j) ^ 2)⁻¹ ≤ ‖c j‖ := by
    refine le_trans ?_ hj
    rw [inv_pow, mul_inv, div_eq_mul_inv]
    gcongr
  have hexp : (A ^ j * ((j : ℝ) ^ j) ^ 2) ^ 2 ≤ Real.exp (b * (j : ℝ) ^ 2) := by
    have e : (A ^ j * ((j : ℝ) ^ j) ^ 2) ^ 2 =
        Real.exp (j * (2 * Real.log A) + j * (4 * Real.log j)) := by
      have e1 : A = Real.exp (Real.log A) := (Real.exp_log hA).symm
      have e2 : (j : ℝ) = Real.exp (Real.log j) := (Real.exp_log hjp).symm
      conv_lhs => rw [e1]
      conv_lhs => enter [1, 2, 1, 1]; rw [e2]
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
        ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [e, Real.exp_le_exp]
    have h3 := mul_le_mul_of_nonneg_left hm hjp.le
    have h4 : 4 * Real.log j ≤ b / 2 * j := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hjp.le
    linarith
  have hB : 0 < A ^ j * ((j : ℝ) ^ j) ^ 2 := by positivity
  have h2 : 1 ≤ Real.exp (b * (j : ℝ) ^ 2) * ‖c j‖ ^ 2 := by
    have h3 := pow_le_pow_left₀ (inv_nonneg.2 hB.le) hlow 2
    have h4 := mul_le_mul hexp h3 (sq_nonneg _) (Real.exp_pos _).le
    rwa [← mul_pow, mul_inv_cancel₀ hB.ne', one_pow] at h4
  exact absurd hj0 (not_lt.2 h2)

/-- ex:cos (2703-2732): the sine coefficients of an eigenfunction. -/
theorem ex_cos {L v E : ℝ} (hL : 0 < L) (hv : v ≠ 0) (c : ℕ → ℂ) (hc : c ≠ 0)
    (hs : Summable fun j => ‖c j‖ ^ 2)
    (hrec : ∀ j : ℕ, 1 ≤ j → (((2 * Real.pi / L) ^ 2 * (j : ℝ) ^ 2 - E : ℝ) : ℂ) * c j =
      -(v / 2 : ℝ) * (c (j - 1) + c (j + 1))) :
    (∃ A > 1, ∀ᶠ j : ℕ in atTop, A⁻¹ ^ j / (j.factorial : ℝ) ^ 2 ≤ ‖c j‖ ∧
      ‖c j‖ ≤ A ^ j / (j.factorial : ℝ) ^ 2) ∧
    (∀ a > 0, Summable fun j : ℕ => Real.exp (a * j) * ‖c j‖ ^ 2) ∧
    (∀ b > 0, ¬ Summable fun j : ℕ => Real.exp (b * j ^ 2) * ‖c j‖ ^ 2) := by
  set κ : ℝ := (2 * Real.pi / L) ^ 2 with hκ
  have hκ0 : 0 < κ := by
    have := Real.pi_pos
    positivity
  have hv0 : 0 < |v| := abs_pos.2 hv
  set D : ℕ → ℝ := fun j => 2 / |v| * |κ * (j : ℝ) ^ 2 - E| with hD
  have hr : ∀ j, 1 ≤ j → ‖c (j - 1) + c (j + 1)‖ = D j * ‖c j‖ := by
    intro j hj
    have h := congrArg norm (hrec j hj)
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_div, abs_two] at h
    simp only [hD]
    field_simp
    linarith
  have hlim : Tendsto (fun j => ‖c j‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hs.tendsto_atTop_zero
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h
  have hDb : ∀ᶠ j : ℕ in atTop, κ / |v| * (j : ℝ) ^ 2 ≤ D j ∧
      D j ≤ 3 * (κ / |v|) * (j : ℝ) ^ 2 := by
    have h : Tendsto (fun j : ℕ => κ * (j : ℝ) ^ 2) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop hκ0
    filter_upwards [h.eventually_ge_atTop (2 * |E|)] with j hj
    have h1 := le_abs_self E
    have h2 := neg_abs_le E
    have h3 := abs_nonneg E
    have h4 : |κ * (j : ℝ) ^ 2 - E| = κ * (j : ℝ) ^ 2 - E := abs_of_nonneg (by linarith)
    have hi : 0 ≤ |v|⁻¹ := inv_nonneg.2 hv0.le
    have e1 : κ / |v| * (j : ℝ) ^ 2 = |v|⁻¹ * (κ * (j : ℝ) ^ 2) := by ring
    have e2 : 3 * (κ / |v|) * (j : ℝ) ^ 2 = |v|⁻¹ * (3 * (κ * (j : ℝ) ^ 2)) := by ring
    have e3 : D j = |v|⁻¹ * (2 * (κ * (j : ℝ) ^ 2 - E)) := by
      simp only [hD, h4]; ring
    rw [e1, e2, e3]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) hi, mul_le_mul_of_nonneg_left (by linarith) hi⟩
  obtain ⟨A, hA, h⟩ := exists_factorial_bounds (div_pos hκ0 hv0) hc hlim hr hDb
  have hA0 : 0 < A := one_pos.trans hA
  exact ⟨⟨A, hA, h⟩, fun a _ => summable_exp_mul_sq hA0 (h.mono fun _ h => h.2) a,
    fun b hb => not_summable_exp_sq_mul_sq hA0 (h.mono fun _ h => h.1) hb⟩

end NYMomentum.J

end
