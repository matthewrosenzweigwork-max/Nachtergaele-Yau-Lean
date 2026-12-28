module

public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Defs.DensityMatrixTail
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weights outside the cutoff at fixed volume

(tex 2770-2784) If `e^{bM} R(M) → ∞` for every `b > 0`, then the integrals of `|1 - φ_M| |p|^j`
and `|1 - |φ_M|²| |p|^j` against the momentum measure do not decay exponentially.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The tail is the mass of the momentum measure outside the ball. -/
theorem momentumMeasure_tail (Γ : DensityMatrix d L) (M : ℝ) :
    Γ.momentumMeasure {p | M < ‖p‖} = Γ.tail M := by
  classical
  have hm : MeasurableSet {p : Space d | M < ‖p‖} := measurableSet_lt measurable_const measurable_norm
  rw [DensityMatrix.momentumMeasure, DensityMatrix.tail, _root_.smul_apply, smul_eq_mul,
    Measure.sum_apply _ hm]
  congr 1
  have h0 := tsum_subtype {k : Mode d | M < ‖momentum L k‖} (fun k => ENNReal.ofReal (Γ.N k))
  refine Eq.trans (tsum_congr fun k => ?_) h0.symm
  rw [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm]
  by_cases hk : M < ‖momentum L k‖
  · rw [Set.indicator_of_mem (show momentum L k ∈ {p : Space d | M < ‖p‖} from hk),
      Set.indicator_of_mem (show k ∈ {k : Mode d | M < ‖momentum L k‖} from hk)]
    simp
  · rw [Set.indicator_of_notMem (show momentum L k ∉ {p : Space d | M < ‖p‖} from hk),
      Set.indicator_of_notMem (show k ∉ {k : Mode d | M < ‖momentum L k‖} from hk)]
    simp

/-- A weight bounded below outside the ball of radius `2M` inherits the divergence. -/
theorem tendsto_weight (Γ : DensityMatrix d L) (ht : ∀ b > 0, Tendsto (fun M : ℝ =>
      ENNReal.ofReal (Real.exp (b * M)) * Γ.tail M) atTop (𝓝 ∞))
    (w : ℝ → Space d → ℝ) (hw : ∀ M ≥ 1, ∀ p, 2 * M < ‖p‖ → 1 / 2 ≤ w M p) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (w M p) ∂Γ.momentumMeasure) atTop (𝓝 ∞) := by
  have h1 : Tendsto (fun M : ℝ => 2 * M) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / 2)) ((ht (b / 2) (half_pos hb)).comp h1)
    (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.mul_top (by simp)] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => le_top)
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hm : MeasurableSet {p : Space d | 2 * M < ‖p‖} :=
    measurableSet_lt measurable_const measurable_norm
  have h3 : ENNReal.ofReal (1 / 2) * Γ.tail (2 * M) ≤
      ∫⁻ p, ENNReal.ofReal (w M p) ∂Γ.momentumMeasure := by
    rw [← momentumMeasure_tail, ← setLIntegral_const]
    exact (setLIntegral_mono' hm fun p hp => ENNReal.ofReal_le_ofReal (hw M hM p hp)).trans
      (setLIntegral_le_lintegral _ _)
  simp only [Function.comp_apply]
  rw [show b / 2 * (2 * M) = b * M by ring, mul_left_comm]
  gcongr

theorem exp_neg_sq_le {M : ℝ} (hM : 1 ≤ M) : Real.exp (-M ^ 2) ≤ 1 / 2 := by
  have h1 : Real.exp (-M ^ 2) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
  linarith [Real.exp_neg_one_lt_half]

theorem weight_fixed (Γ : DensityMatrix d L) (ht : ∀ b > 0, Tendsto (fun M : ℝ =>
      ENNReal.ofReal (Real.exp (b * M)) * Γ.tail M) atTop (𝓝 ∞))
    (φ : ℝ → Space d → ℂ) (hφ : ∀ M p, 2 * M ≤ ‖p‖ → ‖φ M p‖ ≤ Real.exp (-M ^ 2)) (j : ℕ) {b : ℝ}
    (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (‖1 - φ M p‖ * ‖p‖ ^ j) ∂Γ.momentumMeasure) atTop (𝓝 ∞) ∧
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (|1 - ‖φ M p‖ ^ 2| * ‖p‖ ^ j) ∂Γ.momentumMeasure) atTop (𝓝 ∞) := by
  have key (M : ℝ) (hM : 1 ≤ M) (p : Space d) (hp : 2 * M < ‖p‖) :
      ‖φ M p‖ ≤ 1 / 2 ∧ 1 ≤ ‖p‖ ^ j :=
    ⟨(hφ M p hp.le).trans (exp_neg_sq_le hM), one_le_pow₀ (by linarith)⟩
  constructor
  · refine tendsto_weight Γ ht (fun M p => ‖1 - φ M p‖ * ‖p‖ ^ j) (fun M hM p hp => ?_) hb
    obtain ⟨h1, h2⟩ := key M hM p hp
    have h3 : 1 / 2 ≤ ‖1 - φ M p‖ := by
      have := norm_sub_norm_le (1 : ℂ) (φ M p)
      rw [norm_one] at this
      linarith
    nlinarith
  · refine tendsto_weight Γ ht (fun M p => |1 - ‖φ M p‖ ^ 2| * ‖p‖ ^ j) (fun M hM p hp => ?_) hb
    obtain ⟨h1, h2⟩ := key M hM p hp
    have h3 : 1 / 2 ≤ |1 - ‖φ M p‖ ^ 2| := by
      refine le_trans ?_ (le_abs_self _)
      nlinarith [norm_nonneg (φ M p)]
    nlinarith

end NYMomentum.H

end
