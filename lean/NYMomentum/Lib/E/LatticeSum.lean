module

public import NYMomentum.Defs.Momentum
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Lattice sums converge to integrals

For a nonnegative continuous function of compact support, `L^{-d} ∑_p φ(p)` over the momentum
lattice `(2π/L) ℤ^d` converges to `(2π)^{-d} ∫ φ` as `L → ∞`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.E

variable {d : ℕ}

/-- The integer part of a point, coordinate by coordinate. -/
@[expose] noncomputable def fl (x : Fin d → ℝ) : Mode d := fun i => ⌊x i⌋

/-- The integer part is measurable. -/
theorem measurable_fl : Measurable (fl : (Fin d → ℝ) → Mode d) :=
  Measurable.of_eval fun i => Int.measurable_floor.comp (measurable_pi_apply i)

/-- The integer part maps Lebesgue measure to the counting measure. -/
theorem map_fl : (volume : Measure (Fin d → ℝ)).map fl = Measure.count := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply measurable_fl (measurableSet_singleton k), Measure.count_singleton]
  have : (fl ⁻¹' {k} : Set (Fin d → ℝ)) = Set.univ.pi fun i => Set.Ico (k i : ℝ) (k i + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, Set.mem_Ico]
    refine ⟨fun h i => ?_, fun h => funext fun i => Int.floor_eq_iff.2 (h i)⟩
    exact Int.floor_eq_iff.1 (congrFun h i)
  rw [this, Real.volume_pi_Ico]
  simp

/-- A sum over `ℤ^d` as an integral. -/
theorem tsum_eq_lintegral_fl (G : Mode d → ℝ≥0∞) : ∑' k, G k = ∫⁻ x : Fin d → ℝ, G (fl x) := by
  rw [← lintegral_count, ← map_fl, lintegral_map (measurable_of_countable G) measurable_fl]

/-- Scaling of an integral on `ℝ^d`. -/
theorem lintegral_scale {t : ℝ} (ht : 0 < t) {G : (Fin d → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x = ENNReal.ofReal (t ^ d) * ∫⁻ y, G (t • y) := by
  have h := Measure.map_addHaar_smul (volume : Measure (Fin d → ℝ)) ht.ne'
  have h2 : ∫⁻ y, G (t • y) = ENNReal.ofReal ((t ^ d)⁻¹) * ∫⁻ x, G x := by
    rw [← lintegral_map (f := G) hG (measurable_const_smul t), h, lintegral_smul_measure,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, abs_of_pos (by positivity)]
    rfl
  rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

/-- The normalized lattice sum as an integral of a step function. -/
theorem lattice_sum_eq (φ : Space d → ℝ) {L : ℝ} (hL : 0 < L) :
    ENNReal.ofReal ((L ^ d)⁻¹) * ∑' k : Mode d, ENNReal.ofReal (φ (momentum L k)) =
      ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
        ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (φ (momentum L (fl ((L / (2 * Real.pi)) • y)))) := by
  have hp := Real.pi_pos
  have hm : Measurable fun x : Fin d → ℝ => ENNReal.ofReal (φ (momentum L (fl x))) :=
    (measurable_of_countable fun k : Mode d => ENNReal.ofReal (φ (momentum L k))).comp measurable_fl
  rw [tsum_eq_lintegral_fl, lintegral_scale (t := L / (2 * Real.pi)) (by positivity) hm,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [div_pow]
  field_simp

/-- The step function approximates the identity. -/
theorem abs_momentum_fl_sub_le {L : ℝ} (hL : 0 < L) (y : Fin d → ℝ) (i : Fin d) :
    |(momentum L (fl ((L / (2 * Real.pi)) • y))).ofLp i - y i| ≤ 2 * Real.pi / L := by
  have hp := Real.pi_pos
  change |2 * Real.pi / L * ((⌊L / (2 * Real.pi) * y i⌋ : ℤ) : ℝ) - y i| ≤ _
  have h1 := Int.floor_le (L / (2 * Real.pi) * y i)
  have h2 := Int.lt_floor_add_one (L / (2 * Real.pi) * y i)
  have h3 : y i = 2 * Real.pi / L * (L / (2 * Real.pi) * y i) := by field_simp
  have h4 : 0 < 2 * Real.pi / L := by positivity
  set m : ℝ := ((⌊L / (2 * Real.pi) * y i⌋ : ℤ) : ℝ)
  set u : ℝ := L / (2 * Real.pi) * y i
  rw [h3, ← mul_sub, abs_mul, abs_of_pos h4]
  have h5 : |m - u| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc 2 * Real.pi / L * |m - u| ≤ 2 * Real.pi / L * 1 := by gcongr
    _ = 2 * Real.pi / L := mul_one _

/-- **Lattice sums converge to integrals.** -/
theorem tendsto_lattice_sum {φ : Space d → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ls : ι → ℝ} (hL : Tendsto Ls l atTop) :
    Tendsto (fun j => ENNReal.ofReal ((Ls j ^ d)⁻¹) *
      ∑' k : Mode d, ENNReal.ofReal (φ (momentum (Ls j) k))) l
      (𝓝 (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) * ∫⁻ x, ENNReal.ofReal (φ x))) := by
  have hp := Real.pi_pos
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hs
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Space d)
  have e1 : ∫⁻ x, ENNReal.ofReal (φ x) = ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (φ (WithLp.toLp 2 y)) :=
    ((PiLp.volume_preserving_toLp (Fin d)).lintegral_comp
      (ENNReal.measurable_ofReal.comp hc.measurable)).symm
  have e2 : (fun j => ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) * ∫⁻ y : Fin d → ℝ,
      ENNReal.ofReal (φ (momentum (Ls j) (fl ((Ls j / (2 * Real.pi)) • y))))) =ᶠ[l]
      fun j => ENNReal.ofReal ((Ls j ^ d)⁻¹) *
        ∑' k : Mode d, ENNReal.ofReal (φ (momentum (Ls j) k)) := by
    filter_upwards [hL.eventually_gt_atTop 0] with j hj
    exact (lattice_sum_eq φ hj).symm
  refine Tendsto.congr' e2 ?_
  rw [e1]
  refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
  set B : Set (Fin d → ℝ) := Metric.closedBall 0 (|R| + 2 * Real.pi)
  refine tendsto_lintegral_filter_of_dominated_convergence
    (B.indicator fun _ => ENNReal.ofReal M) (Eventually.of_forall fun j => ?_) ?_ ?_ ?_
  · exact (measurable_of_countable fun k : Mode d => ENNReal.ofReal (φ (momentum (Ls j) k))).comp
      (measurable_fl.comp (measurable_const_smul _))
  · filter_upwards [hL.eventually_ge_atTop 1] with j hj
    refine ae_of_all _ fun y => ?_
    have hj0 : 0 < Ls j := by linarith
    by_cases h : y ∈ B
    · rw [Set.indicator_of_mem h]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM _))
    · have h0 : φ (momentum (Ls j) (fl ((Ls j / (2 * Real.pi)) • y))) = 0 := by
        by_contra h1
        refine h ?_
        have h2 := hR (subset_tsupport _ h1)
        rw [mem_closedBall_zero_iff] at h2
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        have h3 := abs_momentum_fl_sub_le hj0 y i
        have h4 : |(momentum (Ls j) (fl ((Ls j / (2 * Real.pi)) • y))).ofLp i| ≤ |R| := by
          have := PiLp.norm_apply_le (momentum (Ls j) (fl ((Ls j / (2 * Real.pi)) • y))) i
          rw [Real.norm_eq_abs] at this
          exact this.trans (h2.trans (le_abs_self R))
        have h5 : 2 * Real.pi / Ls j ≤ 2 * Real.pi := div_le_self (by positivity) hj
        rw [Real.norm_eq_abs]
        rw [abs_le] at h3 h4 ⊢
        constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
      rw [h0, ENNReal.ofReal_zero]
      exact zero_le
  · rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  · refine ae_of_all _ fun y => ?_
    refine (ENNReal.continuous_ofReal.tendsto _).comp ((hc.tendsto _).comp ?_)
    have h1 : Tendsto (fun j => 2 * Real.pi / Ls j) l (𝓝 0) := hL.const_div_atTop _
    have h2 : Tendsto (fun j => fun i =>
        (momentum (Ls j) (fl ((Ls j / (2 * Real.pi)) • y))).ofLp i) l (𝓝 y) := by
      refine tendsto_pi_nhds.2 fun i => ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ h1
      filter_upwards [hL.eventually_gt_atTop 0] with j hj
      exact abs_momentum_fl_sub_le hj y i
    exact ((PiLp.continuous_toLp 2 _).tendsto y).comp h2

end NYMomentum.E

end
