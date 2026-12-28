module

public import NYMomentum.Lib.J.Variation
public import NYMomentum.Lib.K.AvgErr

/-!
# Translations of the scaled multipliers

(2242-2252): bounded measurable functions are continuous in the mean, and therefore the mean
oscillation of the rescaled multipliers at a fixed distance tends to zero.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {βs R : ℝ}

/-- The mean square difference of a function and its translate on the unit torus. -/
def osc {F : Type*} [NormedAddCommGroup F] (b : Torus d 1 → F) (h : Torus d 1) : ℝ :=
  ∫ u, ‖b (u + h) - b u‖ ^ 2

/-- The norm of `L²` as an integral. -/
theorem norm_sq_Lp {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
    (g : Lp F 2 μ) : ‖g‖ ^ 2 = ∫ u, ‖g u‖ ^ 2 ∂μ := by
  have h1 : ‖g‖ = (∫ u, ‖g u‖ ^ ((2 : ℝ≥0∞).toReal) ∂μ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ := by
    rw [Lp.norm_def, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable g)]
  have h2 : (∫ u, ‖g u‖ ^ ((2 : ℝ≥0∞).toReal) ∂μ) = ∫ u, ‖g u‖ ^ 2 ∂μ := by simp
  have h3 : ((2 : ℝ≥0∞).toReal)⁻¹ = 1 / 2 := by simp
  rw [h1, h2, h3, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun u => by positivity)]

/-- **Continuity in the mean.** -/
theorem tendsto_osc {F : Type*} [NormedAddCommGroup F] {b : Torus d 1 → F}
    (hb : AEStronglyMeasurable b) {C₀ : ℝ} (hC : ∀ x, ‖b x‖ ≤ C₀) :
    Tendsto (osc b) (𝓝 0) (𝓝 0) := by
  have hp : MemLp b 2 := MemLp.of_bound hb C₀ (ae_of_all _ hC)
  set f : Lp F 2 (volume : Measure (Torus d 1)) := hp.toLp b with hf
  have hm : ∀ h : Torus d 1, MeasurePreserving (fun u : Torus d 1 => u + h) volume volume :=
    fun h => measurePreserving_add_right volume h
  have hc : Continuous fun h : Torus d 1 =>
      (⟨fun u : Torus d 1 => u + h, by fun_prop⟩ : C(Torus d 1, Torus d 1)) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_snd.add continuous_fst : Continuous fun p : Torus d 1 × Torus d 1 => p.2 + p.1)
  have h1 : Continuous fun h : Torus d 1 => Lp.compMeasurePreserving _ (hm h) f :=
    continuous_const.compMeasurePreservingLp hc hm (by norm_num)
  have h2 : ∀ h : Torus d 1, osc b h = ‖Lp.compMeasurePreserving _ (hm h) f - f‖ ^ 2 := by
    intro h
    rw [norm_sq_Lp, osc]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving _ (hm h) f) f,
      Lp.coeFn_compMeasurePreserving f (hm h), hp.coeFn_toLp,
      (hm h).quasiMeasurePreserving.ae hp.coeFn_toLp] with u k1 k2 k3 k4
    rw [k1, Pi.sub_apply, k2, Function.comp_apply, hf, k3, k4]
  have h4 : osc b 0 = 0 := by simp [osc]
  have h5 : Continuous (osc b) := by
    rw [show osc b = _ from funext h2]
    exact (h1.sub continuous_const).norm.pow 2
  simpa [h4] using h5.tendsto 0

/-- The scaling map preserves the normalized volume. -/
theorem measurePreserving_scaleMap :
    MeasurePreserving (C.scaleMap d L) (nvol d L) (volume : Measure (Torus d 1)) := by
  have hL : 0 < L := Fact.out
  have h0 : (nvol d L).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul _ (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
  have h1 : (Measure.map (C.scaleMap d L) (nvol d L)).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map (nvol d L) (C.scaleHom d L) C.continuous_scaleMap
      C.surjective_scaleMap (by simp)
  have h2 : IsProbabilityMeasure (Measure.map (C.scaleMap d L) (nvol d L)) := ⟨by
    rw [Measure.map_apply C.continuous_scaleMap.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have h3 : IsProbabilityMeasure (volume : Measure (Torus d 1)) := ⟨by
    rw [volume_torus, one_pow, ENNReal.ofReal_one]⟩
  exact ⟨C.continuous_scaleMap.measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- A uniform bound of the volume of balls. -/
def vb (d : ℕ) (r : ℝ) : ℝ := (volume (Metric.closedBall (0 : Space d) r)).toReal

theorem vb_nonneg (d : ℕ) (r : ℝ) : 0 ≤ vb d r := ENNReal.toReal_nonneg

theorem integral_ib_le (r : ℝ) (y : Torus d L) : ∫ x, ib L r y x ≤ vb d r := by
  simp only [ib]
  rw [integral_ind]
  exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (volume_repBall_le r)

/-- Mean oscillation of a rescaled function. -/
theorem osc_scale {F : Type*} [NormedAddCommGroup F] {b : Torus d 1 → F}
    (hb : StronglyMeasurable b) (z : Torus d L) :
    ∫ y, ‖b (C.scaleMap d L (y + z)) - b (C.scaleMap d L y)‖ ^ 2 ∂nvol d L =
      osc b (C.scaleMap d L z) := by
  have h : ∀ y : Torus d L, C.scaleMap d L (y + z) = C.scaleMap d L y + C.scaleMap d L z :=
    fun y => map_add (C.scaleHom d L) y z
  simp only [h]
  have hm : AEStronglyMeasurable (fun u : Torus d 1 => ‖b (u + C.scaleMap d L z) - b u‖ ^ 2)
      volume := ((((hb.comp_measurable (measurable_add_const _)).sub hb).norm).pow 2).aestronglyMeasurable
  have h2 := measurePreserving_scaleMap (d := d) (L := L)
  rw [osc, ← h2.map_eq]
  exact (integral_map h2.measurable.aemeasurable (by rw [h2.map_eq]; exact hm)).symm

/-- The local square oscillation in terms of translations. -/
theorem qy_eq (m : Multipliers d L βs) (r : ℝ) (y : Torus d L) :
    qy m r y = ∫ z, ind d L r z * dd m y (y + z) ^ 2 := by
  rw [qy, ← integral_add_right_eq_self (fun x => ib L r y x * dd m y x ^ 2) y]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ib]
  rw [add_sub_cancel_right, add_comm z y]

/-- The squared oscillation is controlled by the three fields. -/
theorem dd_sq_le_three (m : Multipliers d L βs) (y x : Torus d L) :
    dd m y x ^ 2 ≤ 3 * (‖m.β x - m.β y‖ ^ 2 + ‖m.ξ x - m.ξ y‖ ^ 2 + ‖m.ζ x - m.ζ y‖ ^ 2) := by
  rw [dd, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|m.β x - m.β y| - ‖m.ξ x - m.ξ y‖),
    sq_nonneg (|m.β x - m.β y| - |m.ζ x - m.ζ y|), sq_nonneg (‖m.ξ x - m.ξ y‖ - |m.ζ x - m.ζ y|)]

/-- Bounds everywhere survive the rescaling. -/
theorem PB.scale {m : Multipliers d 1 βs} {C₀ : ℝ} (hm : PB m C₀) : PB (m.scale L) C₀ :=
  fun x => hm (C.scaleMap d L x)

/-- **The mean oscillation of the rescaled multipliers tends to zero** (2242-2252). -/
theorem om_scale_le {m : Multipliers d 1 βs} {C₀ : ℝ} (hm : PB m C₀) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ}
    (hε : 0 < ε) : ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) [Fact (0 < L)], L₀ < L → om (m.scale L) r ≤ ε := by
  have tβ := tendsto_osc (b := m.β) m.meas.2.2.aestronglyMeasurable fun x => (hm x).2.2
  have tξ := tendsto_osc (b := m.ξ) m.meas.2.1.aestronglyMeasurable fun x => (hm x).2.1
  have tζ := tendsto_osc (b := m.ζ) m.meas.1.aestronglyMeasurable fun x => (hm x).1
  have t := (((tβ.add tξ).add tζ).const_mul 3)
  rw [add_zero, add_zero, mul_zero] at t
  have hv := vb_nonneg d r
  have hη : 0 < ε / (vb d r + 1) := by positivity
  obtain ⟨η, hη0, h⟩ := Metric.eventually_nhds_iff.1 (t.eventually_lt_const hη)
  refine ⟨r / η + 1, by positivity, fun L _ hL => ?_⟩
  have hL0 : 0 < L := Fact.out
  have hsm : ∀ z : Torus d L, ‖rep z‖ ≤ r → 3 * (osc m.β (C.scaleMap d L z) +
      osc m.ξ (C.scaleMap d L z) + osc m.ζ (C.scaleMap d L z)) ≤ ε / (vb d r + 1) := by
    intro z hz
    refine (h ?_).le
    rw [dist_zero_right]
    refine (J.norm_scaleMap_le hr hz).trans_lt ?_
    rw [div_lt_iff₀ hL0, ← div_lt_iff₀' hη0]
    linarith
  set M := m.scale L with hM
  have hmM : PB M C₀ := hm.scale
  -- joint integrability
  have hmeas : Measurable fun p : Torus d L × Torus d L =>
      ind d L r p.2 * dd M p.1 (p.1 + p.2) ^ 2 :=
    ((measurable_ind r).comp measurable_snd).mul (((measurable_dd_prod M).comp
      (measurable_fst.prodMk (measurable_fst.add measurable_snd))).pow_const 2)
  have hint : Integrable (fun p : Torus d L × Torus d L =>
      ind d L r p.2 * dd M p.1 (p.1 + p.2) ^ 2) ((nvol d L).prod volume) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((6 * C₀) ^ 2) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ind_nonneg _ _) (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (ind_le_one _ _)).trans (dd_sq_le hmM _ _)
  have e : om M r = ∫ z, (∫ y, ind d L r z * dd M y (y + z) ^ 2 ∂nvol d L) := by
    rw [om, ← integral_integral_swap hint]
    exact integral_congr_ae (ae_of_all _ fun y => qy_eq M r y)
  -- one distance
  have hz : ∀ z : Torus d L, ∫ y, ind d L r z * dd M y (y + z) ^ 2 ∂nvol d L ≤
      ε / (vb d r + 1) * ind d L r z := by
    intro z
    rw [integral_const_mul, mul_comm (ε / _)]
    rcases le_or_gt ‖rep z‖ r with h1 | h1
    · refine mul_le_mul_of_nonneg_left (le_trans ?_ (hsm z h1)) (ind_nonneg _ _)
      have b : ∀ {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
          [SecondCountableTopology F] {b : Torus d 1 → F} (_ : Measurable b)
          (_ : ∀ x, ‖b x‖ ≤ C₀), Integrable (fun y : Torus d L =>
            ‖b (C.scaleMap d L (y + z)) - b (C.scaleMap d L y)‖ ^ 2) (nvol d L) := by
        intro F _ _ _ _ b hb hC
        have hs : Measurable (C.scaleMap d L) := C.continuous_scaleMap.measurable
        refine Integrable.of_bound ((((hb.comp (hs.comp (measurable_add_const z))).sub
          (hb.comp hs)).norm.pow_const 2).aestronglyMeasurable) ((2 * C₀) ^ 2)
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
        linarith [hC (C.scaleMap d L (y + z)), hC (C.scaleMap d L y)]
      have iβ := b m.meas.2.2 fun x => (hm x).2.2
      have iξ := b m.meas.2.1 fun x => (hm x).2.1
      have iζ := b m.meas.1 fun x => (hm x).1
      rw [← osc_scale m.meas.2.2.stronglyMeasurable z, ← osc_scale m.meas.2.1.stronglyMeasurable z,
        ← osc_scale m.meas.1.stronglyMeasurable z, ← integral_add iβ iξ,
        ← integral_add (by exact iβ.add iξ) iζ, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
        (((iβ.add iξ).add iζ).const_mul 3) (ae_of_all _ fun y => ?_)
      exact dd_sq_le_three M y (y + z)
    · rw [ind_of_lt h1, zero_mul, zero_mul]
  have hfin : om M r ≤ ∫ z, ε / (vb d r + 1) * ind d L r z := by
    rw [e]
    exact integral_mono hint.integral_prod_right
      ((integrable_of_bdd (measurable_ind r) (C := 1) fun x => by
        rw [abs_of_nonneg (ind_nonneg _ _)]; exact ind_le_one _ _).const_mul _) hz
  have hv2 : ∫ z, ind d L r z ≤ vb d r := by
    have := integral_ib_le r (0 : Torus d L)
    simpa [ib] using this
  rw [integral_const_mul] at hfin
  refine hfin.trans ((mul_le_mul_of_nonneg_left hv2 hη.le).trans ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end NYMomentum.K

end
