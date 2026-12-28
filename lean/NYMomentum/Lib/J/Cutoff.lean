module

public import NYMomentum.Defs.Space

/-!
# Lower bounds for the cutoff error beyond the cutoff

The two displayed inequalities of (2775-2781).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.J

variable {d : ℕ}

/-- A weighted tail of `ν` beyond `r` is bounded by the integral of any function that dominates
the constant weight there. -/
theorem const_mul_tail_le_lintegral (ν : Measure (Space d)) {r c : ℝ} {g : Space d → ℝ}
    (h : ∀ p : Space d, r < ‖p‖ → c ≤ g p) :
    ENNReal.ofReal c * ν {p | r < ‖p‖} ≤ ∫⁻ p, ENNReal.ofReal (g p) ∂ν := by
  have hm : MeasurableSet {p : Space d | r < ‖p‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [← setLIntegral_const]
  exact (setLIntegral_mono' hm fun p hp => ENNReal.ofReal_le_ofReal (h p hp)).trans
    (setLIntegral_le_lintegral _ _)

/-- The first inequality of (2775-2781): the error `1 - φ`. -/
theorem cutoff_lower_one (ν : Measure (Space d)) (φ : Space d → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ p, 2 * M ≤ ‖p‖ → ‖φ p‖ ≤ Real.exp (-M ^ 2)) (j : ℕ) :
    ENNReal.ofReal ((1 - Real.exp (-M ^ 2)) * (2 * M) ^ j) * ν {p | 2 * M < ‖p‖} ≤
      ∫⁻ p, ENNReal.ofReal (‖1 - φ p‖ * ‖p‖ ^ j) ∂ν := by
  refine const_mul_tail_le_lintegral ν fun p hp => ?_
  have h1 : 1 - Real.exp (-M ^ 2) ≤ ‖1 - φ p‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (φ p)
    rw [norm_one] at h2
    linarith [hφ p hp.le]
  gcongr

/-- The second inequality of (2775-2781): the error `1 - |φ|²`. -/
theorem cutoff_lower_two (ν : Measure (Space d)) (φ : Space d → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ p, 2 * M ≤ ‖p‖ → ‖φ p‖ ≤ Real.exp (-M ^ 2)) (j : ℕ) :
    ENNReal.ofReal ((1 - Real.exp (-2 * M ^ 2)) * (2 * M) ^ j) * ν {p | 2 * M < ‖p‖} ≤
      ∫⁻ p, ENNReal.ofReal (|1 - ‖φ p‖ ^ 2| * ‖p‖ ^ j) ∂ν := by
  refine const_mul_tail_le_lintegral ν fun p hp => ?_
  have h1 : 1 - Real.exp (-2 * M ^ 2) ≤ |1 - ‖φ p‖ ^ 2| := by
    have h2 : ‖φ p‖ ^ 2 ≤ Real.exp (-2 * M ^ 2) := by
      have h3 : Real.exp (-2 * M ^ 2) = Real.exp (-M ^ 2) ^ 2 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [h3]
      exact pow_le_pow_left₀ (norm_nonneg _) (hφ p hp.le) 2
    exact (by linarith : 1 - Real.exp (-2 * M ^ 2) ≤ 1 - ‖φ p‖ ^ 2).trans (le_abs_self _)
  gcongr

end NYMomentum.J

end
