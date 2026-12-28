module

public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.InteractionPeriodic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The mollified box potential

`W = φ * 1_{[-L/2, L/2]}` on the line has `W_L ≡ 1`, since the translates of the interval tile the
line (2734-2740).
-/

open MeasureTheory Filter Topology
open scoped Interval

public section

namespace NYMomentum.J

/-- The box potential as a function of one variable. -/
@[expose] noncomputable def boxFun (φ : ℝ → ℝ) (L t : ℝ) : ℝ :=
  ∫ y in Set.Icc (-(L / 2)) (L / 2), φ (t - y)

variable {φ : ℝ → ℝ} {L δ : ℝ}

/-- The box potential is the integral of `φ` over a window of length `L`. -/
theorem boxFun_eq (hL : 0 < L) (t : ℝ) :
    boxFun φ L t = ∫ u in (t - L / 2)..(t + L / 2), φ u := by
  rw [boxFun, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(L / 2) ≤ L / 2),
    intervalIntegral.integral_comp_sub_left (fun u => φ u) t, sub_neg_eq_add]

/-- The box potential is continuous. -/
theorem continuous_boxFun (hφ : Continuous φ) : Continuous (boxFun φ L) := by
  refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
  exact hφ.comp (continuous_fst.sub continuous_snd)

/-- The box potential is even. -/
theorem boxFun_neg (hL : 0 < L) (hev : ∀ x, φ (-x) = φ x) (t : ℝ) :
    boxFun φ L (-t) = boxFun φ L t := by
  rw [boxFun_eq hL, boxFun_eq hL]
  have h := intervalIntegral.integral_comp_neg (a := t - L / 2) (b := t + L / 2) φ
  simp only [hev] at h
  rw [h]
  congr 1 <;> ring

/-- `φ` vanishes outside `[-δ, δ]`. -/
theorem eq_zero_of_lt_abs (hsupp : tsupport φ ⊆ Set.Icc (-δ) δ) {u : ℝ} (hu : δ < |u|) :
    φ u = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have h1 := hsupp h
  exact absurd (abs_le.2 h1) (not_le.2 hu)

/-- The box potential vanishes beyond `L / 2 + δ`. -/
theorem boxFun_eq_zero (hsupp : tsupport φ ⊆ Set.Icc (-δ) δ) {t : ℝ} (ht : L / 2 + δ < |t|) :
    boxFun φ L t = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => eq_zero_of_lt_abs hsupp ?_
  have h1 : |y| ≤ L / 2 := abs_le.2 hy
  have h2 := abs_sub_abs_le_abs_sub t y
  linarith

/-- The periodization of the box potential is the total integral of `φ`. -/
theorem tsum_boxFun (hL : 0 < L) (hφ : Continuous φ) (hsupp : tsupport φ ⊆ Set.Icc (-δ) δ)
    (hint : ∫ x, φ x = 1) (t : ℝ) : ∑' k : ℤ, boxFun φ L (t + L * k) = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((|t| + L + |δ|) / L)
  rw [div_lt_iff₀ hL] at hN
  have hδ' := le_abs_self δ
  have ht1 := le_abs_self t
  have ht2 := neg_abs_le t
  have hzero : ∀ k ∉ Finset.Ico (-(N : ℤ)) (N : ℤ), boxFun φ L (t + L * k) = 0 := by
    intro k hk
    refine boxFun_eq_zero hsupp ?_
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
    rcases hk with hk | hk
    · have h1 : (k : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hk.le
      have h2 := mul_le_mul_of_nonneg_left h1 hL.le
      refine lt_of_lt_of_le ?_ (neg_le_abs _)
      linarith
    · have h1 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2 := mul_le_mul_of_nonneg_left h1 hL.le
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      linarith
  rw [tsum_eq_sum hzero]
  set a : ℕ → ℝ := fun n => t - L / 2 + L * ((n : ℝ) - N) with ha
  have h1 : ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), boxFun φ L (t + L * k) =
      ∑ n ∈ Finset.range (2 * N), ∫ u in a n..a (n + 1), φ u := by
    have e : Finset.Ico (-(N : ℤ)) (N : ℤ) =
        (Finset.range (2 * N)).image fun n : ℕ => (n : ℤ) - N := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        exact ⟨(k + N).toNat, by omega, by omega⟩
      · rintro ⟨n, hn, rfl⟩
        omega
    rw [e, Finset.sum_image fun x _ y _ h => by simpa using h]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [boxFun_eq hL]
    congr 1 <;> simp only [ha] <;> push_cast <;> ring
  rw [h1, intervalIntegral.sum_integral_adjacent_intervals
    fun n _ => hφ.intervalIntegrable _ _, ← hint]
  have ha0 : a 0 = t - L / 2 - L * N := by
    simp only [ha, Nat.cast_zero]; ring
  have haN : a (2 * N) = t - L / 2 + L * N := by
    simp only [ha]; push_cast; ring
  have hle : a 0 ≤ a (2 * N) := by
    have := mul_nonneg hL.le (Nat.cast_nonneg (α := ℝ) N)
    rw [ha0, haN]; linarith
  rw [intervalIntegral.integral_of_le hle]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => eq_zero_of_lt_abs hsupp ?_
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le, ha0, haN] at hu
  rcases hu with hu | hu
  · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- The norm on the line. -/
theorem norm_space_one (x : Space 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

/-- (2734-2740): the box potential is a nonzero interaction with `W_L ≡ 1`. -/
theorem ex_box_exists [Fact (0 < L)] (hδ : 0 < δ) (hδL : δ < L / 2) (hs : Continuous φ)
    (hev : ∀ x, φ (-x) = φ x) (hint : ∫ x, φ x = 1) (hsupp : tsupport φ ⊆ Set.Icc (-δ) δ) :
    ∃ W : Interaction 1 (L / 2 + δ),
      (∀ x : Space 1, W.toFun x = ∫ y in Set.Icc (-(L / 2)) (L / 2), φ (x 0 - y)) ∧
      W.toFun ≠ 0 ∧ ∀ x, W.periodic L x = 1 := by
  have hL : 0 < L := Fact.out
  have h0 : boxFun φ L 0 = 1 := by
    rw [boxFun_eq hL, zero_sub, zero_add, intervalIntegral.integral_of_le (by linarith), ← hint]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => eq_zero_of_lt_abs hsupp ?_
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with hu | hu
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  refine ⟨⟨fun x => boxFun φ L (x 0),
    (continuous_boxFun hs).comp (PiLp.continuous_apply 2 _ 0),
    fun x => boxFun_neg hL hev (x 0), ?_⟩, fun x => rfl, fun h => ?_, fun x => ?_⟩
  · refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff, norm_space_one]
    by_contra h
    exact hx (boxFun_eq_zero hsupp (not_le.1 h))
  · have h1 := congrFun h 0
    change boxFun φ L 0 = 0 at h1
    rw [h0] at h1
    exact one_ne_zero h1
  · rw [Interaction.periodic]
    rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
    exact tsum_boxFun hL hs hsupp hint ((rep x).ofLp 0)

end NYMomentum.J

end
