module

public import NYMomentum.Defs.Momentum
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The mollifier: averages over a small cube

Every coordinate is shifted by `σ (s₁ + s₂ + s₃ + s₄)` with independent uniform `s_l ∈ [0,1]`. The
characteristic function of this shift decays like the fourth power of the momentum.
-/

open MeasureTheory Filter Topology

public section

namespace NYMomentum.H

variable {d : ℕ} {n : ℕ}

/-- The probability space of the shifts. -/
abbrev Cube (n d : ℕ) := Fin n → Fin d → Fin 4 → unitInterval

/-- The shift at scale `σ`. -/
@[expose] noncomputable def sh (σ : ℝ) (s : Cube n d) (j : Fin n) (i : Fin d) : ℝ :=
  σ * ∑ l, (s j i l : ℝ)

theorem continuous_sh (σ : ℝ) : Continuous (sh σ : Cube n d → Fin n → Fin d → ℝ) := by
  unfold sh
  fun_prop

theorem abs_sh_le {σ : ℝ} (hσ : 0 ≤ σ) (s : Cube n d) (j : Fin n) (i : Fin d) :
    |sh σ s j i| ≤ 4 * σ := by
  have h0 : 0 ≤ ∑ l, (s j i l : ℝ) := Finset.sum_nonneg fun l _ => (s j i l).2.1
  have h1 : ∑ l, (s j i l : ℝ) ≤ 4 := by
    calc ∑ l, (s j i l : ℝ) ≤ ∑ _l : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun l _ => (s j i l).2.2
      _ = 4 := by simp
  rw [sh, abs_of_nonneg (mul_nonneg hσ h0)]
  nlinarith

/-- The characteristic function of the uniform distribution. -/
theorem norm_integral_uniform_pow_le (q : ℝ) :
    ‖∫ x : unitInterval, Complex.exp (-(Complex.I * (q : ℂ) * ((x : ℝ) : ℂ)))‖ ^ 4 ≤ 25 / (1 + q ^ 2) ^ 2 := by
  set a := ‖∫ x : unitInterval, Complex.exp (-(Complex.I * (q : ℂ) * ((x : ℝ) : ℂ)))‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  have hn (x : ℝ) : ‖Complex.exp (-(Complex.I * (q : ℂ) * (x : ℂ)))‖ = 1 := by
    have : -(Complex.I * (q : ℂ) * (x : ℂ)) = ((-(q * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h1 : a ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := (volume : Measure unitInterval)) (C := 1)
      (f := fun x : unitInterval => Complex.exp (-(Complex.I * (q : ℂ) * ((x : ℝ) : ℂ))))
      (Eventually.of_forall fun x => (hn x).le)
    simpa using this
  have h2 : a * |q| ≤ 2 := by
    by_cases hq : q = 0
    · simp [hq]
    have hc : -(Complex.I * (q : ℂ)) ≠ 0 := by simp [hq]
    have e : ∫ x : unitInterval, Complex.exp (-(Complex.I * (q : ℂ) * ((x : ℝ) : ℂ))) =
        (Complex.exp (-(Complex.I * (q : ℂ))) - 1) / (-(Complex.I * (q : ℂ))) := by
      have h3 := unitInterval.measurePreserving_subtypeVal.integral_comp
        unitInterval.measurableEmbedding_subtypeVal
        (fun x : ℝ => Complex.exp (-(Complex.I * (q : ℂ) * (x : ℂ))))
      rw [h3, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have h4 := integral_exp_mul_complex (a := 0) (b := 1) hc
      simp only [neg_mul] at h4
      rw [h4]; simp
    have h5 : a = ‖Complex.exp (-(Complex.I * (q : ℂ))) - 1‖ / |q| := by
      rw [ha, e, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    rw [h5, div_mul_cancel₀ _ (abs_ne_zero.2 hq)]
    refine (norm_sub_le _ _).trans ?_
    have := hn 1
    rw [Complex.ofReal_one, mul_one] at this
    rw [this, norm_one]; norm_num
  rw [le_div_iff₀ (by positivity)]
  have h6 : a ^ 2 * (1 + q ^ 2) ≤ 5 := by
    have h7 : (a * |q|) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, sq_abs] at h7
    nlinarith
  calc a ^ 4 * (1 + q ^ 2) ^ 2 = (a ^ 2 * (1 + q ^ 2)) ^ 2 := by ring
    _ ≤ 5 ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
    _ = 25 := by norm_num

/-- The Fourier multiplier of the average. -/
theorem norm_integral_cube_le {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (p : Fin n → Fin d → ℝ) :
    ‖∫ s : Cube n d, Complex.exp (-∑ j, ∑ i, Complex.I * (p j i : ℂ) * (sh σ s j i : ℂ))‖ ≤
      ∏ j, ∏ i, (25 * σ⁻¹ ^ 4 / (1 + p j i ^ 2) ^ 2) := by
  have e (s : Cube n d) : Complex.exp (-∑ j, ∑ i, Complex.I * (p j i : ℂ) * (sh σ s j i : ℂ)) =
      ∏ j, ∏ i, ∏ l, Complex.exp (-(Complex.I * ((σ * p j i : ℝ) : ℂ) * ((s j i l : ℝ) : ℂ))) := by
    simp only [← Complex.exp_sum, sh]
    congr 1
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [e]
  rw [integral_fintype_prod_volume_eq_prod (fun (j : Fin n) (s : Fin d → Fin 4 → unitInterval) =>
    ∏ i, ∏ l, Complex.exp (-(Complex.I * ((σ * p j i : ℝ) : ℂ) * ((s i l : ℝ) : ℂ)))), norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [integral_fintype_prod_volume_eq_prod (fun (i : Fin d) (s : Fin 4 → unitInterval) =>
    ∏ l, Complex.exp (-(Complex.I * ((σ * p j i : ℝ) : ℂ) * ((s l : ℝ) : ℂ)))), norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [integral_fintype_prod_volume_eq_pow (fun x : unitInterval =>
    Complex.exp (-(Complex.I * ((σ * p j i : ℝ) : ℂ) * ((x : ℝ) : ℂ)))), norm_pow, Fintype.card_fin]
  refine (norm_integral_uniform_pow_le _).trans ?_
  have h1 : σ ^ 2 * (1 + p j i ^ 2) ≤ 1 + (σ * p j i) ^ 2 := by
    rw [mul_pow]
    nlinarith
  have h2 : (σ ^ 2 * (1 + p j i ^ 2)) ^ 2 ≤ (1 + (σ * p j i) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  calc 25 / (1 + (σ * p j i) ^ 2) ^ 2 ≤ 25 / (σ ^ 2 * (1 + p j i ^ 2)) ^ 2 := by gcongr
    _ = _ := by field_simp

end NYMomentum.H

end
