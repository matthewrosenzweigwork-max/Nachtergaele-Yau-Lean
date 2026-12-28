module

public import NYMomentum.Lib.D.Unique

/-!
# Smallness spreads through the zero set of the interaction (tex 1206-1240)

Let `B_i = β_i A_i + O(e^{-cM_i})`, where `β_i` are averages of a continuous function `β` over balls
of radii tending to zero. If `β` vanishes on a ball but not everywhere, then `A_i` is exponentially
small on some ball.
-/

open MeasureTheory Filter Topology Metric

public section

namespace NYMomentum.H

variable {N : ℕ}

/-- An eventual exponential bound holds for all indices. -/
theorem bound_all {ι : Type*} {S : Set ι} {f : ℕ → ι → ℝ} {M : ℕ → ℝ} {c C : ℝ}
    (hf : ∀ i, ∃ K : ℝ, ∀ y ∈ S, f i y ≤ K)
    (h : ∀ᶠ i in atTop, ∀ y ∈ S, f i y ≤ C * Real.exp (-c * M i)) :
    ∃ C' : ℝ, ∀ i, ∀ y ∈ S, f i y ≤ C' * Real.exp (-c * M i) := by
  choose K hK using hf
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 h
  have h0 : ∀ j ∈ Finset.range i₀, 0 ≤ |K j| * Real.exp (c * M j) := fun j _ => by positivity
  refine ⟨|C| + ∑ j ∈ Finset.range i₀, |K j| * Real.exp (c * M j), fun i y hy => ?_⟩
  have hs := Finset.sum_nonneg h0
  by_cases hi : i₀ ≤ i
  · refine (hi₀ i hi y hy).trans ?_
    gcongr
    linarith [le_abs_self C]
  · have h1 := Finset.single_le_sum h0 (Finset.mem_range.2 (not_le.1 hi))
    calc f i y ≤ |K i| := (hK i y hy).trans (le_abs_self _)
      _ = |K i| * Real.exp (c * M i) * Real.exp (-c * M i) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := by
          gcongr
          linarith [abs_nonneg C]

/-- The maximal ball on which a function vanishes. -/
theorem exists_maximal_ball {β : EuclideanSpace ℝ (Fin N) → ℂ} {x₀ x₁ : EuclideanSpace ℝ (Fin N)}
    {r₀ : ℝ} (hr₀ : 0 < r₀) (h0 : ∀ y ∈ ball x₀ r₀, β y = 0) (h1 : β x₁ ≠ 0) :
    ∃ r > 0, (∀ y ∈ ball x₀ r, β y = 0) ∧ ∀ r' > r, ∃ y ∈ ball x₀ r', β y ≠ 0 := by
  set S := {r : ℝ | ∀ y ∈ ball x₀ r, β y = 0} with hS
  have hb : BddAbove S := by
    refine ⟨dist x₁ x₀, fun r hr => ?_⟩
    by_contra! h
    exact h1 (hr x₁ (mem_ball.2 h))
  have h2 : r₀ ≤ sSup S := le_csSup hb h0
  refine ⟨sSup S, hr₀.trans_le h2, fun y hy => ?_, fun r' hr' => ?_⟩
  · obtain ⟨r, hr, hyr⟩ := exists_lt_of_lt_csSup ⟨r₀, h0⟩ (mem_ball.1 hy)
    exact hr y (mem_ball.2 hyr)
  · by_contra! h
    exact absurd (le_csSup hb h) (not_le.2 hr')

/-- Smallness of `A_i` on some ball. -/
theorem exists_ball_small {τ : ℝ} (hτ : 0 < τ) (G : Set (EuclideanSpace ℂ (Fin N)) → ℝ)
    {M : ℕ → ℝ} (hM : ∀ i, 0 ≤ M i) (B : ℕ → EuclideanSpace ℂ (Fin N) → ℂ)
    (hB : ∀ i, ExpGrowth τ G (M i) (B i)) (hBb : ∀ i, ∃ K : ℝ, ∀ y, ‖B i (realPt y)‖ ≤ K)
    (A : ℕ → EuclideanSpace ℝ (Fin N) → ℂ) {β : EuclideanSpace ℝ (Fin N) → ℂ} (hβ : Continuous β)
    (βi : ℕ → EuclideanSpace ℝ (Fin N) → ℂ)
    (hβi : ∀ ρ > 0, ∀ᶠ i in atTop, ∀ y v e, (∀ z ∈ ball y ρ, ‖β z - v‖ ≤ e) → ‖βi i y - v‖ ≤ e)
    {c C : ℝ} (hc : 0 < c)
    (hBA : ∀ i y, ‖B i (realPt y) - βi i y * A i y‖ ≤ C * Real.exp (-c * M i))
    {x₀ x₁ : EuclideanSpace ℝ (Fin N)} {r₀ : ℝ} (hr₀ : 0 < r₀) (h0 : ∀ y ∈ ball x₀ r₀, β y = 0)
    (h1 : β x₁ ≠ 0) :
    ∃ x, ∃ r > 0, ∃ C' c' : ℝ, 0 < c' ∧ ∀ᶠ i in atTop, ∀ y ∈ ball x r,
      ‖A i y‖ ≤ C' * Real.exp (-c' * M i) := by
  obtain ⟨r, hr, hz, hmax⟩ := exists_maximal_ball hr₀ h0 h1
  obtain ⟨R', hR', C₁, hC₁⟩ := D.spread_past hτ G M B hB x₀ hr hc (by
    intro s _ hs
    obtain ⟨C', hC'⟩ := bound_all (S := ball x₀ s) (f := fun i y => ‖B i (realPt y)‖) (M := M)
      (c := c) (C := C) (fun i => (hBb i).imp fun K hK y _ => hK y) (by
        filter_upwards [hβi (r - s) (by linarith)] with i hi y hy
        have h2 := hi y 0 0 fun z hz' => by
          rw [hz z, sub_zero, norm_zero]
          rw [mem_ball] at *
          linarith [dist_triangle z y x₀]
        rw [sub_zero] at h2
        have h3 : βi i y = 0 := norm_le_zero_iff.1 h2
        have h4 := hBA i y
        rwa [h3, zero_mul, sub_zero] at h4)
    exact ⟨C', fun i _ y hy => hC' i y hy⟩)
  obtain ⟨y₁, hy₁, hne⟩ := hmax R' hR'
  have hv : 0 < ‖β y₁‖ := norm_pos_iff.2 hne
  obtain ⟨s, hs, hsβ⟩ := Metric.continuousAt_iff.1 hβ.continuousAt (‖β y₁‖ / 2) (half_pos hv)
  set s' := min (s / 2) (R' - dist y₁ x₀) with hs'
  have hs'0 : 0 < s' := lt_min (half_pos hs) (by linarith [mem_ball.1 hy₁])
  refine ⟨y₁, s', hs'0, (|C₁| + |C|) * (2 / ‖β y₁‖), c / 2, half_pos hc, ?_⟩
  filter_upwards [hβi (s / 2) (half_pos hs)] with i hi y hy
  have h2 : ‖βi i y - β y₁‖ ≤ ‖β y₁‖ / 2 := hi y _ _ fun z hz' => by
    rw [← dist_eq_norm]
    refine (hsβ ?_).le
    rw [mem_ball] at *
    linarith [dist_triangle z y y₁, min_le_left (s / 2) (R' - dist y₁ x₀)]
  have h3 : ‖β y₁‖ / 2 ≤ ‖βi i y‖ := by
    have := norm_sub_norm_le (β y₁) (βi i y)
    rw [norm_sub_rev] at this
    linarith
  have hy' : y ∈ ball x₀ R' := by
    rw [mem_ball] at *
    linarith [dist_triangle y y₁ x₀, min_le_right (s / 2) (R' - dist y₁ x₀)]
  have h4 := hC₁ i (hM i) y hy'
  have h5 := hBA i y
  have h6 : ‖βi i y‖ * ‖A i y‖ ≤ (|C₁| + |C|) * Real.exp (-(c / 2) * M i) := by
    have e : βi i y * A i y = B i (realPt y) - (B i (realPt y) - βi i y * A i y) := by ring
    rw [← norm_mul, e]
    refine (norm_sub_le _ _).trans ?_
    have h7 : Real.exp (-c * M i) ≤ Real.exp (-(c / 2) * M i) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc.le (hM i)])
    calc _ ≤ |C₁| * Real.exp (-(c / 2) * M i) + |C| * Real.exp (-(c / 2) * M i) := by
          refine add_le_add (h4.trans ?_) (h5.trans ?_)
          · gcongr; exact le_abs_self _
          · exact mul_le_mul (le_abs_self _) h7 (Real.exp_pos _).le (abs_nonneg _)
      _ = _ := by ring
  have h8 : ‖β y₁‖ / 2 * ‖A i y‖ ≤ (|C₁| + |C|) * Real.exp (-(c / 2) * M i) :=
    (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h6
  calc ‖A i y‖ = 2 / ‖β y₁‖ * (‖β y₁‖ / 2 * ‖A i y‖) := by field_simp
    _ ≤ 2 / ‖β y₁‖ * ((|C₁| + |C|) * Real.exp (-(c / 2) * M i)) := by gcongr
    _ = _ := by ring

end NYMomentum.H

end
