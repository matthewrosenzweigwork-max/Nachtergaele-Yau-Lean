module

public import NYMomentum.Defs.SparseMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The sparse measure of (366-379)
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.J

/-- `r_j ≥ j + 2`. -/
theorem le_sparseR (j : ℕ) : (j : ℝ) + 2 ≤ sparseR j := by
  induction j with
  | zero => simp [sparseR]
  | succ j ih =>
    have h2 : 2 ≤ sparseR j := by
      have := Nat.cast_nonneg (α := ℝ) j
      linarith
    have h3 : 4 * sparseR j ≤ sparseR j ^ 3 := by
      have : 4 ≤ sparseR j ^ 2 := by nlinarith
      calc 4 * sparseR j ≤ sparseR j ^ 2 * sparseR j := by
            exact mul_le_mul_of_nonneg_right this (by linarith)
        _ = sparseR j ^ 3 := by ring
    change _ ≤ sparseR j ^ 3
    push_cast
    linarith

/-- `r_j ≥ 2`. -/
theorem two_le_sparseR (j : ℕ) : 2 ≤ sparseR j := by
  have := Nat.cast_nonneg (α := ℝ) j
  linarith [le_sparseR j]

/-- The radii are strictly increasing. -/
theorem strictMono_sparseR : StrictMono sparseR := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h := two_le_sparseR j
  change sparseR j < sparseR j ^ 3
  calc sparseR j = sparseR j ^ 1 := (pow_one _).symm
    _ < sparseR j ^ 3 := pow_lt_pow_right₀ (by linarith) (by norm_num)

/-- The radii tend to infinity. -/
theorem tendsto_sparseR : Tendsto sparseR atTop atTop :=
  tendsto_atTop_mono (fun j => (by linarith [le_sparseR j] : (j : ℝ) ≤ sparseR j))
    tendsto_natCast_atTop_atTop

/-- The exponential moment as a series. -/
theorem lintegral_exp_sparseMeasure (a : ℝ) :
    ∫⁻ r, ENNReal.ofReal (Real.exp (a * r)) ∂sparseMeasure =
      ∑' j, ENNReal.ofReal (Real.exp (a * sparseR j ^ 3 - sparseR j ^ 2)) := by
  rw [sparseMeasure, lintegral_sum_measure]
  refine tsum_congr fun j => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  congr 2
  change -sparseR j ^ 2 + a * sparseR j ^ 3 = _
  ring

/-- All positive exponential moments are infinite. -/
theorem tsum_exp_sparse_eq_top {a : ℝ} (ha : 0 < a) :
    ∑' j, ENNReal.ofReal (Real.exp (a * sparseR j ^ 3 - sparseR j ^ 2)) = ∞ := by
  by_contra h
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h
  have h1 : ∀ᶠ j in atTop, ENNReal.ofReal (Real.exp (a * sparseR j ^ 3 - sparseR j ^ 2)) < 1 :=
    h0.eventually_lt_const one_pos
  obtain ⟨j, hj, hj'⟩ := (h1.and (tendsto_sparseR.eventually_ge_atTop a⁻¹)).exists
  refine absurd hj (not_lt.2 (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_)))
  have h2 : 1 ≤ a * sparseR j := by
    have h := mul_le_mul_of_nonneg_left hj' ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at h
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (sparseR j))
  have e : a * sparseR j * sparseR j ^ 2 = a * sparseR j ^ 3 := by ring
  linarith

/-- The tail of the sparse measure beyond `r_j`. -/
theorem sparseMeasure_Ioi (j : ℕ) :
    sparseMeasure (Set.Ioi (sparseR j)) =
      ∑' k, ENNReal.ofReal (Real.exp (-sparseR (j + k) ^ 2)) := by
  rw [sparseMeasure, Measure.sum_apply _ measurableSet_Ioi]
  have h : ∀ i, (ENNReal.ofReal (Real.exp (-sparseR i ^ 2)) • Measure.dirac (sparseR (i + 1)))
      (Set.Ioi (sparseR j)) =
      if j ≤ i then ENNReal.ofReal (Real.exp (-sparseR i ^ 2)) else 0 := by
    intro i
    rw [smul_apply, Measure.dirac_apply' _ measurableSet_Ioi, smul_eq_mul]
    have e : sparseR (i + 1) ∈ Set.Ioi (sparseR j) ↔ j ≤ i := by
      rw [Set.mem_Ioi, strictMono_sparseR.lt_iff_lt, Nat.lt_succ_iff]
    rw [Set.indicator_apply]
    simp only [e, Pi.one_apply, mul_ite, mul_one, mul_zero]
  simp_rw [h]
  rw [← (add_right_injective j).tsum_eq]
  · exact tsum_congr fun k => ite_eq_left (Nat.le_add_right j k)
  · intro i hi
    have hji : j ≤ i := by
      by_contra h'
      exact hi (ite_eq_right h')
    exact ⟨i - j, Nat.add_sub_cancel' hji⟩

/-- Consecutive weights decay at least by a factor two. -/
theorem exp_sparse_le (j k : ℕ) :
    Real.exp (-sparseR (j + k) ^ 2) ≤ Real.exp (-sparseR j ^ 2) * (1 / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 := two_le_sparseR (j + k)
    have h3 : sparseR (j + k) ^ 2 + 1 ≤ sparseR (j + (k + 1)) ^ 2 := by
      change _ ≤ (sparseR (j + k) ^ 3) ^ 2
      have h4 : 4 ≤ sparseR (j + k) ^ 2 := by nlinarith
      have h5 : 16 ≤ sparseR (j + k) ^ 4 := by
        have h := mul_le_mul h4 h4 (by norm_num) (sq_nonneg _)
        nlinarith
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (sparseR (j + k)))
      have e : sparseR (j + k) ^ 4 * sparseR (j + k) ^ 2 = (sparseR (j + k) ^ 3) ^ 2 := by ring
      linarith
    have h7 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
    calc Real.exp (-sparseR (j + (k + 1)) ^ 2)
        ≤ Real.exp (-sparseR (j + k) ^ 2) * Real.exp (-1) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          linarith
      _ ≤ (Real.exp (-sparseR j ^ 2) * (1 / 2) ^ k) * (1 / 2) :=
          mul_le_mul ih h7 (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- The tail is at most twice its first term. -/
theorem sparseMeasure_Ioi_le (j : ℕ) :
    sparseMeasure (Set.Ioi (sparseR j)) ≤ ENNReal.ofReal (2 * Real.exp (-sparseR j ^ 2)) := by
  have hs : Summable fun k : ℕ => Real.exp (-sparseR j ^ 2) * (1 / 2 : ℝ) ^ k :=
    summable_geometric_two.mul_left _
  have h : ∑' k : ℕ, Real.exp (-sparseR j ^ 2) * (1 / 2 : ℝ) ^ k =
      2 * Real.exp (-sparseR j ^ 2) := by
    rw [tsum_mul_left, tsum_geometric_two, mul_comm]
  rw [sparseMeasure_Ioi, ← h, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  exact tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (exp_sparse_le j k)

/-- The tail beats every exponential in `r_j`. -/
theorem tendsto_mul_sparseMeasure_Ioi {c : ℝ} (hc : 0 < c) :
    Tendsto (fun j => ENNReal.ofReal (c * sparseR j * Real.exp (c * sparseR j)) *
      sparseMeasure (Set.Ioi (sparseR j))) atTop (𝓝 0) := by
  have h : Tendsto (fun j => ENNReal.ofReal (2 * c * Real.exp (-sparseR j))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_sparseR).const_mul (2 * c)
    rw [mul_zero] at h
    simpa using ENNReal.tendsto_ofReal h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [tendsto_sparseR.eventually_ge_atTop (c + 2)] with j hj
  have h0 := two_le_sparseR j
  refine (mul_le_mul_right (sparseMeasure_Ioi_le j) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : sparseR j ≤ Real.exp (sparseR j) := by linarith [Real.add_one_le_exp (sparseR j)]
  have h2 : sparseR j * Real.exp (c * sparseR j) * Real.exp (-sparseR j ^ 2) ≤
      Real.exp (-sparseR j) := by
    calc sparseR j * Real.exp (c * sparseR j) * Real.exp (-sparseR j ^ 2)
        ≤ Real.exp (sparseR j) * Real.exp (c * sparseR j) * Real.exp (-sparseR j ^ 2) := by gcongr
      _ = Real.exp (sparseR j + c * sparseR j + -sparseR j ^ 2) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-sparseR j) := by
          refine Real.exp_le_exp.2 ?_
          have h := mul_le_mul_of_nonneg_left hj (by linarith : (0 : ℝ) ≤ sparseR j)
          nlinarith
  calc c * sparseR j * Real.exp (c * sparseR j) * (2 * Real.exp (-sparseR j ^ 2))
      = 2 * c * (sparseR j * Real.exp (c * sparseR j) * Real.exp (-sparseR j ^ 2)) := by ring
    _ ≤ 2 * c * Real.exp (-sparseR j) := by gcongr

end NYMomentum.J

end
