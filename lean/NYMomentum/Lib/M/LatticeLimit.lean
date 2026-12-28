module

public import NYMomentum.Lib.I.FreeLimit

/-!
# Lattice sums of functions that are continuous almost everywhere

Riemann sums over the momentum lattice converge for bounded functions that vanish off a ball and
are continuous at almost every point.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.M

variable {d : ℕ}

/-- A lattice sum is the integral of a step function. -/
theorem lattice_sum_eq (L : ℝ) [Fact (0 < L)] (φ : Space d → ℝ≥0∞) :
    ENNReal.ofReal ((L ^ d)⁻¹) * ∑' k : Mode d, φ (momentum L k) =
      ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) * ∫⁻ p : Space d, φ (momentum L (I.fl L p)) := by
  have hL : 0 < L := Fact.out
  rw [I.lintegral_fl (L := L) fun k => φ (momentum L k), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [div_pow]
  have := Real.pi_pos
  field_simp

/-- **Riemann sums over the momentum lattice.** -/
theorem tendsto_lattice_sum_ae {φ : Space d → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ∞) (hφ : ∀ p, φ p ≤ M)
    {r : ℝ} (hr : ∀ p, r < ‖p‖ → φ p = 0) (hc : ∀ᵐ p, ContinuousAt φ p) {Ls : ℕ → ℝ}
    [∀ j, Fact (0 < Ls j)] (hL : Tendsto Ls atTop atTop) :
    Tendsto (fun j => ENNReal.ofReal ((Ls j ^ d)⁻¹) * ∑' k : Mode d, φ (momentum (Ls j) k)) atTop
      (𝓝 (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) * ∫⁻ p, φ p)) := by
  simp_rw [lattice_sum_eq]
  refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
  have hstep : Tendsto (fun j => ((d : ℝ) + 1) * (2 * Real.pi / Ls j)) atTop (𝓝 0) := by
    have h := (hL.const_div_atTop (2 * Real.pi)).const_mul ((d : ℝ) + 1)
    rwa [mul_zero] at h
  set B : Set (Space d) := Metric.closedBall 0 (r + 1)
  refine tendsto_lintegral_filter_of_dominated_convergence (B.indicator fun _ => M)
    (Eventually.of_forall fun j => ?_) ?_ ?_ ?_
  · exact (measurable_of_countable fun k : Mode d => φ (momentum (Ls j) k)).comp (I.measurable_fl _)
  · filter_upwards [hstep.eventually_le_const one_pos] with j hj
    refine ae_of_all _ fun p => ?_
    by_cases h : p ∈ B
    · rw [Set.indicator_of_mem h]
      exact hφ _
    · rw [Set.indicator_of_notMem h, hr _ ?_]
      rw [mem_closedBall_zero_iff, not_le] at h
      have h1 := I.norm_sub_momentum_fl (L := Ls j) p
      have h2 := norm_sub_norm_le p (momentum (Ls j) (I.fl (Ls j) p))
      linarith
  · rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
    exact ENNReal.mul_ne_top hM measure_closedBall_lt_top.ne
  · filter_upwards [hc] with p hp
    refine hp.tendsto.comp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun _ => ?_) hstep
    rw [norm_sub_rev]
    exact I.norm_sub_momentum_fl p

/-- Lattice sums of a continuous function over the modes in a ball. -/
theorem tendsto_lattice_ball {f : Space d → ℝ≥0∞} (hf : Continuous f) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfM : ∀ p, f p ≤ M) {k : ℝ} (hk : 0 < k) {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)]
    (hL : Tendsto Ls atTop atTop) (S : ℕ → Finset (Mode d))
    (hS : ∀ j q, q ∈ S j ↔ ‖momentum (Ls j) q‖ ≤ k) :
    Tendsto (fun j => ENNReal.ofReal ((Ls j ^ d)⁻¹) * ∑ q ∈ S j, f (momentum (Ls j) q)) atTop
      (𝓝 (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) * ∫⁻ p in {p : Space d | ‖p‖ ≤ k}, f p)) := by
  have hB : {p : Space d | ‖p‖ ≤ k} = Metric.closedBall 0 k := by
    ext p; simp
  have h := tendsto_lattice_sum_ae (d := d) (φ := {p : Space d | ‖p‖ ≤ k}.indicator f) hM
    (fun p => (Set.indicator_le_self _ _ p).trans (hfM p)) (r := k)
    (fun p hp => Set.indicator_of_notMem (fun h : ‖p‖ ≤ k => absurd h (not_le.2 hp)) _) ?_ hL
  · rw [lintegral_indicator (hB ▸ Metric.isClosed_closedBall.measurableSet)] at h
    refine h.congr fun j => ?_
    congr 1
    rw [tsum_eq_sum (s := S j) fun q hq =>
      Set.indicator_of_notMem (fun h : ‖momentum (Ls j) q‖ ≤ k => hq ((hS j q).2 h)) _]
    exact Finset.sum_congr rfl fun q hq =>
      Set.indicator_of_mem (show ‖momentum (Ls j) q‖ ≤ k from (hS j q).1 hq) _
  · have h0 : volume (Metric.sphere (0 : Space d) k) = 0 :=
      Measure.addHaar_sphere_of_ne_zero volume 0 hk.ne'
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp
    rw [mem_sphere_zero_iff_norm] at hp
    rcases lt_or_gt_of_ne hp with h | h
    · refine (hf.continuousAt).congr ?_
      filter_upwards [(continuous_norm.tendsto p).eventually_lt_const h] with q hq
      exact (Set.indicator_of_mem (show ‖q‖ ≤ k from hq.le) _).symm
    · refine (continuousAt_const (y := (0 : ℝ≥0∞))).congr ?_
      filter_upwards [(continuous_norm.tendsto p).eventually_const_lt h] with q hq
      exact (Set.indicator_of_notMem (fun h : ‖q‖ ≤ k => absurd h (not_le.2 hq)) _).symm

end NYMomentum.M

end
