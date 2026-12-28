module

public import NYMomentum.Defs.Decomposition
public import NYMomentum.Defs.Interaction

/-!
# Splitting off a repulsive core

(2128-2139): from the decomposition `W = W₀ + W₁` we obtain `a > 0` and an even continuous cutoff
`0 ≤ θ ≤ 1`, equal to one near zero, such that `W - a θ` is positive semidefinite on nonnegative
weights. If `W ≥ 0`, then also `a θ ≤ W`.
-/

open MeasureTheory Filter Topology

public section

namespace NYMomentum.K

variable {d : ℕ} {R : ℝ}

/-- `W₁(0) ≥ 0`. -/
theorem posDef_zero_nonneg {W : Interaction d R} (D : Decomposition W) : 0 ≤ D.W₁ 0 := by
  have h := (D.posDef 1 fun _ => 0).dotProduct_mulVec_nonneg (fun _ => 1)
  simpa [dotProduct, Matrix.mulVec] using h

/-- `W₁(x) ≤ W₁(0)`. -/
theorem posDef_le_zero {W : Interaction d R} (D : Decomposition W) (x : Space d) :
    D.W₁ x ≤ D.W₁ 0 := by
  have hp := D.posDef 2 ![x, 0]
  have hs : D.W₁ (-x) = D.W₁ x := by simpa using hp.isHermitian.apply 0 1
  have h := hp.dotProduct_mulVec_nonneg ![1, -1]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hs] at h
  linarith

/-- (2128-2139): the repulsive core. -/
theorem exists_split (W : Interaction d R) (D : Decomposition W) :
    ∃ (a r : ℝ) (θ W' : Interaction d R), 0 < a ∧ 0 < r ∧ (∀ x, 0 ≤ θ.toFun x) ∧
      (∀ x, θ.toFun x ≤ 1) ∧ (∀ x, ‖x‖ ≤ r → θ.toFun x = 1) ∧
      (∀ x, W.toFun x = W'.toFun x + a * θ.toFun x) ∧
      (∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → Space d), (∀ i, 0 ≤ s i) →
        0 ≤ ∑ i, ∑ j, s i * s j * W'.toFun (x i - x j)) ∧
      ((∀ x, 0 ≤ W.toFun x) → ∀ x, a * θ.toFun x ≤ W.toFun x) := by
  set a := D.W₀ 0 / 2 with ha
  have ha0 : 0 < a := half_pos D.pos_zero
  have hW1 := posDef_zero_nonneg D
  have h1 : ∀ᶠ x in 𝓝 (0 : Space d), a + D.W₁ 0 < W.toFun x := by
    refine W.continuous'.continuousAt.eventually_const_lt ?_
    rw [D.sum_eq, ha]
    linarith [D.pos_zero]
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set r := r₀ / 4 with hr
  have hr0 : 0 < r := by positivity
  set g : Space d → ℝ := fun x => max 0 (min 1 (2 - ‖x‖ / r)) with hg
  have hgc : Continuous g := by fun_prop
  have hg0 : ∀ x, 2 * r ≤ ‖x‖ → g x = 0 := by
    intro x hx
    have : 2 ≤ ‖x‖ / r := (le_div_iff₀ hr0).2 hx
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hsub : tsupport g ⊆ Metric.closedBall 0 (2 * r) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    exact hx (hg0 x h.le)
  have hballR : Metric.closedBall (0 : Space d) (2 * r) ⊆ Metric.closedBall 0 R := by
    intro x hx
    refine W.support' (subset_tsupport _ ?_)
    have h2 := hball x (by
      rw [mem_ball_zero_iff]
      rw [mem_closedBall_zero_iff] at hx
      rw [hr] at hx
      linarith)
    exact (by linarith : (0 : ℝ) < W.toFun x).ne'
  set θ : Interaction d R :=
    ⟨g, hgc, fun x => by simp only [hg, norm_neg], hsub.trans hballR⟩ with hθ
  have hW'c : Continuous fun x => W.toFun x - a * g x :=
    W.continuous'.sub (continuous_const.mul hgc)
  set W' : Interaction d R := ⟨fun x => W.toFun x - a * g x, hW'c, fun x => by
    simp only [W.even', hg, norm_neg], by
      refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
      by_contra h
      refine hx ?_
      have h3 : W.toFun x = 0 := by
        by_contra h4
        exact h (W.support' (subset_tsupport _ h4))
      have h5 : g x = 0 := by
        by_contra h4
        exact h ((hsub.trans hballR) (subset_tsupport _ h4))
      change W.toFun x - a * g x = 0
      rw [h3, h5, mul_zero, sub_zero]⟩ with hW'
  have hg1 : ∀ x, 0 ≤ g x := fun x => le_max_left _ _
  have hg2 : ∀ x, g x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  -- the cutoff is dominated by `W₀`
  have hle : ∀ x, a * g x ≤ D.W₀ x := by
    intro x
    rcases lt_or_ge ‖x‖ (2 * r) with hx | hx
    · have h2 := hball x (by rw [mem_ball_zero_iff]; linarith)
      have h3 := D.sum_eq x
      have h4 := posDef_le_zero D x
      nlinarith [hg2 x]
    · rw [hg0 x hx, mul_zero]
      exact D.nonneg x
  refine ⟨a, r, θ, W', ha0, hr0, hg1, hg2, fun x hx => ?_, fun x => ?_, fun n s x hs => ?_,
    fun h0 x => ?_⟩
  · have : ‖x‖ / r ≤ 1 := (div_le_one hr0).2 hx
    change max 0 (min 1 (2 - ‖x‖ / r)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · change W.toFun x = W.toFun x - a * g x + a * g x
    ring
  · have hp := (D.posDef n x).dotProduct_mulVec_nonneg s
    have h1 : ∑ i, ∑ j, s i * s j * D.W₁ (x i - x j) =
        dotProduct (star s) (Matrix.mulVec (Matrix.of fun i j => D.W₁ (x i - x j)) s) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, star_trivial]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    refine (h1.symm ▸ hp : 0 ≤ ∑ i, ∑ j, s i * s j * D.W₁ (x i - x j)).trans ?_
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hs i) (hs j))
    change D.W₁ (x i - x j) ≤ W.toFun (x i - x j) - a * g (x i - x j)
    linarith [hle (x i - x j), D.sum_eq (x i - x j)]
  · rcases lt_or_ge ‖x‖ (2 * r) with hx | hx
    · have h2 := hball x (by rw [mem_ball_zero_iff]; linarith)
      change a * g x ≤ W.toFun x
      nlinarith [hg2 x]
    · change a * g x ≤ W.toFun x
      rw [hg0 x hx, mul_zero]
      exact h0 x

end NYMomentum.K

end
