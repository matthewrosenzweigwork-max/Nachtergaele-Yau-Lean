module

public import NYMomentum.Defs.MultipliersScale
public import NYMomentum.Defs.MultipliersVariation

/-!
# The oscillation of a slowly varying temperature

(2103-2105): if `β₀` is continuous, the variation of `β₀(x / L)` over distances `R` tends to zero.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.J

variable {d : ℕ}

/-- The image of a point of norm at most `R` under the scaling map is within `R / L` of zero. -/
theorem norm_scaleMap_le {L : ℝ} [Fact (0 < L)] {R : ℝ} (hR : 0 ≤ R) {z : Torus d L}
    (hz : ‖rep z‖ ≤ R) : ‖C.scaleMap d L z‖ ≤ R / L := by
  have hL : 0 < L := Fact.out
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hR hL.le)).2 fun i => ?_
  have h1 : |(rep z).ofLp i| ≤ R := by
    have h := (PiLp.norm_apply_le (rep z) i).trans hz
    rwa [Real.norm_eq_abs] at h
  refine (QuotientAddGroup.norm_mk_le_norm).trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hL]
  gcongr

/-- (2103-2105): for continuous `β₀`, the variation of the rescaled field tends to zero. -/
theorem variation_tendsto_zero {βs : ℝ} (m : Multipliers d 1 βs) (hc : Continuous m.β) (R : ℝ)
    (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hL : Tendsto Ls atTop atTop) :
    Tendsto (fun j => (m.scale (Ls j)).variation R) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    obtain ⟨e, -, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    exact ⟨e, ENNReal.ofReal_pos.1 he, heε.le⟩
  have hu : UniformContinuous fun x => √(m.β x) :=
    CompactSpace.uniformContinuous_of_continuous (Real.continuous_sqrt.comp hc)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu e he
  have hR : ∀ᶠ j in atTop, max R 0 / Ls j < δ :=
    (hL.const_div_atTop (max R 0)).eventually_lt_const hδ
  filter_upwards [hR] with j hj
  refine essSup_le_of_ae_le _ (ae_of_all _ fun z => ?_)
  dsimp only
  split
  · next hz =>
    refine (ENNReal.ofReal_le_ofReal ?_).trans heε
    have h1 := norm_scaleMap_le (le_max_right R 0) (hz.trans (le_max_left R 0))
    have h2 : C.scaleMap d (Ls j) (z.1 - z.2) =
        C.scaleMap d (Ls j) z.1 - C.scaleMap d (Ls j) z.2 :=
      map_sub (C.scaleHom d (Ls j)) z.1 z.2
    have h3 : dist (C.scaleMap d (Ls j) z.1) (C.scaleMap d (Ls j) z.2) < δ := by
      rw [dist_eq_norm, ← h2]
      exact h1.trans_lt hj
    have h4 := h h3
    rw [Real.dist_eq] at h4
    exact h4.le
  · exact zero_le

end NYMomentum.J

end
