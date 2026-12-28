module

public import NYMomentum.Defs.Config
public import NYMomentum.Lib.K.TorusDist

/-!
# The number of close pairs

(2151-2166): the number of pairs at distance at most `R` is bounded by a constant times the number
of pairs at distance at most `2r`, uniformly in the volume. In place of a partition into cubes we
integrate the number of particles `N(x)` in a ball of radius `r` around `x`: `∫ N²` counts pairs at
distance at most `2r`, and pairs at distance at most `R` are bounded by a double integral of
`N(x) N(x')`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.K

variable {d : ℕ}

/-- The indicator of the ball of radius `r` on the torus. -/
@[expose] noncomputable def ind (d : ℕ) (L : ℝ) [Fact (0 < L)] (r : ℝ) (x : Torus d L) : ℝ :=
  Set.indicator {x : Torus d L | ‖rep x‖ ≤ r} 1 x

section
variable {L : ℝ} [Fact (0 < L)]

theorem measurable_ind (r : ℝ) : Measurable (ind d L r) :=
  measurable_const.indicator (measurableSet_repBall r)

theorem ind_nonneg (r : ℝ) (x : Torus d L) : 0 ≤ ind d L r x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem ind_le_one (r : ℝ) (x : Torus d L) : ind d L r x ≤ 1 :=
  Set.indicator_le_self' (f := (1 : Torus d L → ℝ)) (fun _ _ => zero_le_one) _

theorem ind_of_le {r : ℝ} {x : Torus d L} (h : ‖rep x‖ ≤ r) : ind d L r x = 1 :=
  Set.indicator_of_mem (s := {x : Torus d L | ‖rep x‖ ≤ r}) h _

theorem ind_of_lt {r : ℝ} {x : Torus d L} (h : r < ‖rep x‖) : ind d L r x = 0 :=
  Set.indicator_of_notMem (s := {x : Torus d L | ‖rep x‖ ≤ r}) (not_le.2 h) _

/-- A product of numbers in the unit interval is at most one. -/
theorem le_one_mul {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

theorem ind_neg (r : ℝ) (x : Torus d L) : ind d L r (-x) = ind d L r x := by
  rcases le_or_gt ‖rep x‖ r with h | h
  · rw [ind_of_le h, ind_of_le (by rwa [norm_rep_neg])]
  · rw [ind_of_lt h, ind_of_lt (by rwa [norm_rep_neg])]

theorem ind_sub_comm (r : ℝ) (x y : Torus d L) : ind d L r (x - y) = ind d L r (y - x) := by
  rw [← neg_sub, ind_neg]

/-- Integrals of translated indicators. -/
theorem integral_ind (r : ℝ) (y : Torus d L) :
    ∫ x, ind d L r (x - y) = volume.real {x : Torus d L | ‖rep x‖ ≤ r} := by
  rw [integral_sub_right_eq_self (fun x => ind d L r x) y]
  exact integral_indicator_one (measurableSet_repBall r)

/-- Bounded measurable functions on the torus are integrable. -/
theorem integrable_of_bdd {f : Torus d L → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    Integrable f :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ h)

variable {n : ℕ}

/-- The pair count in finite volume. -/
theorem pair_count_aux (r R : ℝ) (X : Config d L n) :
    (volume.real {x : Torus d L | ‖rep x‖ ≤ r}) ^ 2 * ∑ i, ∑ j, ind d L R (X i - X j) ≤
      volume.real {x : Torus d L | ‖rep x‖ ≤ R + 2 * r} *
        (volume.real {x : Torus d L | ‖rep x‖ ≤ r} * ∑ i, ∑ j, ind d L (2 * r) (X i - X j)) := by
  set v := volume.real {x : Torus d L | ‖rep x‖ ≤ r} with hv
  set v' := volume.real {x : Torus d L | ‖rep x‖ ≤ R + 2 * r} with hv'
  set N : Torus d L → ℝ := fun x => ∑ i, ind d L r (x - X i) with hN
  have hNm : Measurable N := Finset.measurable_fun_sum _ fun i _ =>
    (measurable_ind r).comp (measurable_id.sub_const _)
  have hN0 : ∀ x, 0 ≤ N x := fun x => Finset.sum_nonneg fun i _ => ind_nonneg _ _
  have hNn : ∀ x, N x ≤ n := fun x => by
    refine (Finset.sum_le_sum fun i _ => ind_le_one r (x - X i)).trans ?_
    simp
  have hi1 : ∀ i x, |ind d L r (x - X i)| ≤ 1 := fun i x => by
    rw [abs_of_nonneg (ind_nonneg _ _)]; exact ind_le_one _ _
  -- the first estimate
  have h1 : ∀ x' : Torus d L, ∀ i j, v * (ind d L R (X i - X j) * ind d L r (x' - X j)) ≤
      ∫ x, ind d L r (x - X i) * (ind d L r (x' - X j) * ind d L (R + 2 * r) (x - x')) := by
    intro x' i j
    rcases le_or_gt ‖rep (X i - X j)‖ R with h | h
    · rcases le_or_gt ‖rep (x' - X j)‖ r with h' | h'
      · rw [ind_of_le h, ind_of_le h', one_mul, mul_one, hv, ← integral_ind r (X i)]
        refine le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
        simp only [one_mul]
        rcases le_or_gt ‖rep (x - X i)‖ r with h2 | h2
        · rw [ind_of_le h2, ind_of_le, one_mul]
          have h3 := norm_rep_sub_le x (X i) x'
          have h4 := norm_rep_sub_le (X i) (X j) x'
          rw [norm_rep_sub_comm (X j) x'] at h4
          linarith
        · rw [ind_of_lt h2, zero_mul]
      · simp [ind_of_lt h']
    · rw [ind_of_lt h, zero_mul, mul_zero]
      exact integral_nonneg fun x => mul_nonneg (ind_nonneg _ _)
        (mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _))
  have hint : ∀ x' : Torus d L, ∀ i j, Integrable fun x : Torus d L =>
      ind d L r (x - X i) * (ind d L r (x' - X j) * ind d L (R + 2 * r) (x - x')) := by
    intro x' i j
    refine integrable_of_bdd (C := 1) (((measurable_ind r).comp (measurable_id.sub_const _)).mul
      (((measurable_ind (R + 2 * r)).comp (measurable_id.sub_const _)).const_mul _)) fun x => ?_
    rw [abs_of_nonneg (mul_nonneg (ind_nonneg _ _) (mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)))]
    exact le_one_mul (ind_le_one _ _) (mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _))
      (le_one_mul (ind_le_one _ _) (ind_nonneg _ _) (ind_le_one _ _))
  -- `∫∫ N(x) N(x') 1(x - x')`
  have h2 : ∀ x' : Torus d L, v * ∑ i, ∑ j, ind d L R (X i - X j) * ind d L r (x' - X j) ≤
      ∫ x, N x * (N x' * ind d L (R + 2 * r) (x - x')) := by
    intro x'
    have e : (fun x => N x * (N x' * ind d L (R + 2 * r) (x - x'))) = fun x =>
        ∑ i, ∑ j, ind d L r (x - X i) * (ind d L r (x' - X j) * ind d L (R + 2 * r) (x - x')) := by
      funext x
      simp only [hN]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint x' i j,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint x' i j, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h1 x' i j
  have hF : Measurable fun p : Torus d L × Torus d L => ind d L (R + 2 * r) (p.1 - p.2) :=
    (measurable_ind _).comp (measurable_fst.sub measurable_snd)
  have hbd : ∀ a b : Torus d L, |N a ^ 2 * ind d L (R + 2 * r) (a - b)| ≤ (n : ℝ) ^ 2 := by
    intro a b
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (ind_nonneg _ _))]
    refine (mul_le_of_le_one_right (sq_nonneg _) (ind_le_one _ _)).trans ?_
    exact pow_le_pow_left₀ (hN0 a) (hNn a) 2
  have hA : Integrable (fun p : Torus d L × Torus d L =>
      N p.1 ^ 2 * ind d L (R + 2 * r) (p.1 - p.2)) (volume.prod volume) :=
    Integrable.of_bound (((hNm.comp measurable_fst).pow_const 2).mul hF).aestronglyMeasurable
      ((n : ℝ) ^ 2) (ae_of_all _ fun p => hbd p.1 p.2)
  have hB : Integrable (fun p : Torus d L × Torus d L =>
      N p.2 ^ 2 * ind d L (R + 2 * r) (p.1 - p.2)) (volume.prod volume) :=
    Integrable.of_bound (((hNm.comp measurable_snd).pow_const 2).mul hF).aestronglyMeasurable
      ((n : ℝ) ^ 2) (ae_of_all _ fun p => by rw [ind_sub_comm]; exact hbd p.2 p.1)
  have hC : Integrable (fun p : Torus d L × Torus d L =>
      N p.1 * (N p.2 * ind d L (R + 2 * r) (p.1 - p.2))) (volume.prod volume) := by
    refine Integrable.of_bound ((hNm.comp measurable_fst).mul
      ((hNm.comp measurable_snd).mul hF)).aestronglyMeasurable ((n : ℝ) * n) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hN0 _) (mul_nonneg (hN0 _) (ind_nonneg _ _)))]
    exact mul_le_mul (hNn _) ((mul_le_of_le_one_right (hN0 _) (ind_le_one _ _)).trans (hNn _))
      (mul_nonneg (hN0 _) (ind_nonneg _ _)) (by positivity)
  -- the second estimate
  have h3 : v ^ 2 * ∑ i, ∑ j, ind d L R (X i - X j) ≤
      ∫ x', ∫ x, N x * (N x' * ind d L (R + 2 * r) (x - x')) := by
    have e : v ^ 2 * ∑ i, ∑ j, ind d L R (X i - X j) =
        ∫ x' : Torus d L, v * ∑ i, ∑ j, ind d L R (X i - X j) * ind d L r (x' - X j) := by
      have hij : ∀ i j, Integrable fun x' : Torus d L =>
          ind d L R (X i - X j) * ind d L r (x' - X j) := fun i j =>
        (integrable_of_bdd ((measurable_ind r).comp (measurable_id.sub_const _)) (hi1 j)).const_mul _
      rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j,
        sq, mul_assoc, Finset.mul_sum (a := v)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hij i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_ind, mul_comm]
    rw [e]
    refine integral_mono ?_ hC.swap.integral_prod_left h2
    refine (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_).const_mul v
    exact (integrable_of_bdd ((measurable_ind r).comp (measurable_id.sub_const _)) (hi1 j)).const_mul _
  have h4 : ∫ x', ∫ x, N x * (N x' * ind d L (R + 2 * r) (x - x')) ≤ v' * ∫ x, N x ^ 2 := by
    have e1 : ∫ x', ∫ x, N x * (N x' * ind d L (R + 2 * r) (x - x')) =
        ∫ p : Torus d L × Torus d L, N p.1 * (N p.2 * ind d L (R + 2 * r) (p.1 - p.2))
          ∂(volume.prod volume) := (integral_prod_symm _ hC).symm
    have e2 : ∫ p : Torus d L × Torus d L, N p.1 ^ 2 * ind d L (R + 2 * r) (p.1 - p.2)
        ∂(volume.prod volume) = v' * ∫ x, N x ^ 2 := by
      rw [integral_prod _ hA, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [integral_const_mul, mul_comm]
      congr 1
      simp only [ind_sub_comm _ x]
      exact integral_ind _ _
    have e3 : ∫ p : Torus d L × Torus d L, N p.2 ^ 2 * ind d L (R + 2 * r) (p.1 - p.2)
        ∂(volume.prod volume) = v' * ∫ x, N x ^ 2 := by
      rw [integral_prod_symm _ hB, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [integral_const_mul, mul_comm]
      congr 1
      exact integral_ind _ _
    have e4 : ∫ p : Torus d L × Torus d L, N p.1 * (N p.2 * ind d L (R + 2 * r) (p.1 - p.2))
        ∂(volume.prod volume) ≤ ∫ p : Torus d L × Torus d L,
          (1 / 2 * (N p.1 ^ 2 * ind d L (R + 2 * r) (p.1 - p.2)) +
            1 / 2 * (N p.2 ^ 2 * ind d L (R + 2 * r) (p.1 - p.2))) ∂(volume.prod volume) := by
      refine integral_mono hC ((hA.const_mul _).add (hB.const_mul _)) fun p => ?_
      simp only
      have h5 := ind_nonneg (R + 2 * r) (p.1 - p.2)
      nlinarith [mul_nonneg h5 (sq_nonneg (N p.1 - N p.2))]
    rw [e1]
    refine e4.trans (le_of_eq ?_)
    rw [integral_add (hA.const_mul _) (hB.const_mul _), integral_const_mul, integral_const_mul,
      e2, e3]
    ring
  -- the third estimate
  have h5 : ∫ x, N x ^ 2 ≤ v * ∑ i, ∑ j, ind d L (2 * r) (X i - X j) := by
    have hij : ∀ i j, Integrable fun x : Torus d L => ind d L r (x - X i) * ind d L r (x - X j) := by
      intro i j
      refine integrable_of_bdd (C := 1) (((measurable_ind r).comp (measurable_id.sub_const _)).mul
        ((measurable_ind r).comp (measurable_id.sub_const _))) fun x => ?_
      rw [abs_of_nonneg (mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _))]
      exact le_one_mul (ind_le_one _ _) (ind_nonneg _ _) (ind_le_one _ _)
    have e : (fun x => N x ^ 2) = fun x => ∑ i, ∑ j, ind d L r (x - X i) * ind d L r (x - X j) := by
      funext x
      rw [sq, hN, Finset.sum_mul_sum]
    rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hij i j, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_or_gt ‖rep (X i - X j)‖ (2 * r) with h | h
    · rw [ind_of_le h, mul_one, hv, ← integral_ind r (X i)]
      refine integral_mono (hij i j)
        (integrable_of_bdd ((measurable_ind r).comp (measurable_id.sub_const _)) (hi1 i)) fun x => ?_
      exact mul_le_of_le_one_right (ind_nonneg _ _) (ind_le_one _ _)
    · rw [ind_of_lt h, mul_zero]
      refine le_of_eq (integral_eq_zero_of_ae (ae_of_all _ fun x => ?_))
      change ind d L r (x - X i) * ind d L r (x - X j) = 0
      rcases le_or_gt ‖rep (x - X i)‖ r with h2 | h2
      · rw [ind_of_lt (x := x - X j), mul_zero]
        by_contra h3
        have h4 := norm_rep_sub_le (X i) x (X j)
        rw [norm_rep_sub_comm (X i) x] at h4
        linarith
      · rw [ind_of_lt h2, zero_mul]
  exact h3.trans (h4.trans (mul_le_mul_of_nonneg_left h5 measureReal_nonneg))

end

/-- (2151-2166): **the number of pairs at distance at most `R`**, uniformly in the volume. -/
theorem pair_count (d : ℕ) {r : ℝ} (hr : 0 < r) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (L : ℝ) [Fact (0 < L)], 2 * r < L → ∀ (n : ℕ) (X : Config d L n),
      ∑ i, ∑ j, ind d L R (X i - X j) ≤ C * ∑ i, ∑ j, ind d L (2 * r) (X i - X j) := by
  set b := volume.real (Metric.closedBall (0 : Space d) r) with hb
  set b' := volume.real (Metric.closedBall (0 : Space d) (R + 2 * r)) with hb'
  have hb0 : 0 < b := ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ hr).ne'
    measure_closedBall_lt_top.ne
  refine ⟨b' / b, by positivity, fun L _ hL n X => ?_⟩
  have h := pair_count_aux r R X
  have e1 : volume.real {x : Torus d L | ‖rep x‖ ≤ r} = b := by
    rw [measureReal_def, volume_repBall hL, hb, measureReal_def]
  have e2 : volume.real {x : Torus d L | ‖rep x‖ ≤ R + 2 * r} ≤ b' :=
    ENNReal.toReal_mono measure_closedBall_lt_top.ne (volume_repBall_le _)
  rw [e1] at h
  have hS : 0 ≤ ∑ i, ∑ j, ind d L (2 * r) (X i - X j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ind_nonneg _ _
  have h2 : b ^ 2 * ∑ i, ∑ j, ind d L R (X i - X j) ≤
      b' * (b * ∑ i, ∑ j, ind d L (2 * r) (X i - X j)) :=
    h.trans (mul_le_mul_of_nonneg_right e2 (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ hb0]
  refine le_of_mul_le_mul_left ?_ hb0
  linarith

end NYMomentum.K

end
