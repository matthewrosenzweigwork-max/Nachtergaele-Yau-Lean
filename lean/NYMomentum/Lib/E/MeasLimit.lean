module

public import NYMomentum.Defs.TightDense
public import NYMomentum.Lib.E.FiniteVolume
public import NYMomentum.Lib.E.Static
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Limits of dominated measures and conservation of the mass

A sequence of measures dominated by a tight sequence has limits along ultrafilters, and the limits
are dominated by the limit of the tight sequence. The mass of the momentum measure is conserved by
the evolution, so the limits are nonzero.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ}

/-- Comparison of finite measures by integrals of continuous functions. -/
theorem le_two_smul_of_integral_le {μ ν : Measure (Space d)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ f : Space d →ᵇ ℝ, (∀ p, 0 ≤ f p) → ∫ p, f p ∂μ ≤ 2 * ∫ p, f p ∂ν) :
    μ ≤ (2 : ℝ≥0∞) • ν := by
  have h3 : ∀ V : Set (Space d), IsOpen V → μ V ≤ 2 * ν V := by
    intro V hV
    rw [hV.measure_eq_biSup_integral_continuous μ]
    refine iSup_le fun f => iSup_le fun hf => iSup_le fun hf0 => iSup_le fun hfp => iSup_le
      fun hf1 => ?_
    have hb : ∀ p, ‖f p‖ ≤ 1 := fun p => by
      rw [Real.norm_of_nonneg (hfp p)]; exact hf1 p
    let g : Space d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf 1 hb
    have h1 := ENNReal.ofReal_le_ofReal (h g hfp)
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    gcongr
    have hi : Integrable (fun p => g p) ν :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hfp),
      ← lintegral_indicator_one hV.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_one.2 (hf1 x)
    · have h4 : g x = 0 := hf0 hx
      rw [Set.indicator_of_notMem hx, h4]; simp
  refine Measure.le_iff.2 fun s hs => ?_
  rw [smul_apply, smul_eq_mul, s.measure_eq_iInf_isOpen ν]
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ∞ := by simp
  rw [ENNReal.mul_iInf_of_ne h20 h2t]
  refine le_iInf fun V => ?_
  rw [ENNReal.mul_iInf_of_ne h20 h2t]
  refine le_iInf fun hV => ?_
  rw [ENNReal.mul_iInf_of_ne h20 h2t]
  exact le_iInf fun hVo => (measure_mono hV).trans (h3 V hVo)

/-- **Limits of dominated measures.** -/
theorem exists_limit_of_le {m : ℕ → Measure (Space d)} (h : TightDense m) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) {ν : Measure (Space d)} [IsFiniteMeasure ν]
    (hν : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂m (s j)) atTop (𝓝 (∫ p, f p ∂ν)))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) {M : ℕ → Measure (Space d)}
    (hM : ∀ᶠ j in atTop, M j ≤ (2 : ℝ≥0∞) • m (s j)) :
    ∃ μ : Measure (Space d), IsFiniteMeasure μ ∧ (∀ᶠ j in atTop, IsFiniteMeasure (M j)) ∧
      (∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂M j) U (𝓝 (∫ p, f p ∂μ))) ∧
      μ ≤ (2 : ℝ≥0∞) • ν := by
  obtain ⟨c, hc1, hc2⟩ := exists_between h.upper
  have e1 : ∀ᶠ j in atTop, m (s j) Set.univ < c :=
    hs.eventually (eventually_lt_of_limsup_lt hc1)
  obtain ⟨J, hJ⟩ := h.tight
  have e2 : ∀ᶠ j in atTop, J ≤ s j := hs.eventually (eventually_ge_atTop J)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hJ
  have hu : ∀ n : ℕ, (0 : ℝ≥0∞) < ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) := fun n => by
    rw [ENNReal.coe_pos]; positivity
  choose K hK hKm using fun n : ℕ => hJ _ (hu n)
  have hfin : ∀ᶠ j in atTop, IsFiniteMeasure (M j) := by
    filter_upwards [e1, hM] with j hj1 hj2
    refine ⟨(hj2 Set.univ).trans_lt ?_⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (hj1.trans hc2)
  classical
  let F : ℕ → FiniteMeasure (Space d) := fun j =>
    if hj : IsFiniteMeasure (M j) then ⟨M j, hj⟩ else 0
  have hF : ∀ᶠ j in atTop, (F j : Measure (Space d)) = M j := by
    filter_upwards [hfin] with j hj
    have e : F j = ⟨M j, hj⟩ := dite_eq_left hj
    rw [e]
    rfl
  have hu0 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ≥0) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul 2
    simpa using this
  have hcomp := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (E := Space d)
    (u := fun n : ℕ => 2 * (1 / ((n : ℝ≥0) + 1))) (K := K) (2 * c.toNNReal) hu0 hK
    (Or.inl inferInstance)
  have hmem : ∀ᶠ j in (U : Filter ℕ), F j ∈ {μ : FiniteMeasure (Space d) |
      μ.mass ≤ 2 * c.toNNReal ∧ ∀ n, μ (K n)ᶜ ≤ 2 * (1 / ((n : ℝ≥0) + 1))} := by
    refine hU ?_
    filter_upwards [e1, e2, hM, hF] with j hj1 hj2 hj3 hj4
    refine ⟨?_, fun n => ?_⟩
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, hj4, ENNReal.coe_mul,
        ENNReal.coe_toNNReal hc2.ne]
      refine (hj3 Set.univ).trans ?_
      rw [smul_apply, smul_eq_mul]
      exact mul_le_mul_right hj1.le _
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hj4,
        ENNReal.coe_mul]
      refine (hj3 _).trans ?_
      rw [smul_apply, smul_eq_mul]
      exact mul_le_mul_right (hKm n _ ⟨s j, hj2, rfl⟩) _
  obtain ⟨μ, -, hμ⟩ := hcomp.ultrafilter_le_nhds (U.map F) (le_principal_iff.2 hmem)
  have hμ' : Tendsto F U (𝓝 μ) := hμ
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto] at hμ'
  have hlim : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂M j) U (𝓝 (∫ p, f p ∂(μ : Measure
      (Space d)))) := fun f => (hμ' f).congr' (hU (hF.mono fun j hj => by simp only [hj]))
  refine ⟨μ, inferInstance, hfin, hlim, le_two_smul_of_integral_le fun f hf => ?_⟩
  refine le_of_tendsto_of_tendsto (hlim f) (((hν f).mono_left hU).const_mul 2) (hU ?_)
  filter_upwards [hM, e1] with j hj1 hj2
  have i1 : IsFiniteMeasure (m (s j)) := ⟨hj2.trans hc2⟩
  have i2 : Integrable (fun p => f p) ((2 : ℝ≥0∞) • m (s j)) :=
    (f.integrable (m (s j))).smul_measure (by simp)
  refine (integral_mono_measure hj1 (ae_of_all _ hf) i2).trans_eq ?_
  rw [integral_smul_measure]
  simp

/-- The limit is nonzero if the masses agree. -/
theorem pos_of_mass_eq {m : ℕ → Measure (Space d)} (h : TightDense m) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    {M : ℕ → Measure (Space d)} {μ : Measure (Space d)} [IsFiniteMeasure μ]
    (hfin : ∀ᶠ j in atTop, IsFiniteMeasure (M j))
    (hμ : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂M j) U (𝓝 (∫ p, f p ∂μ)))
    (hM : ∀ᶠ j in atTop, M j Set.univ = m (s j) Set.univ) : 0 < μ Set.univ := by
  obtain ⟨c, hc0, hc⟩ := exists_between h.lower
  have h1 : ∀ᶠ j in atTop, c < m (s j) Set.univ := hs.eventually (eventually_lt_of_lt_liminf hc)
  have h3 := hμ (BoundedContinuousFunction.const _ 1)
  have hct : c ≠ ∞ := (hc.trans_le le_top).ne
  have h4 : c.toReal ≤ ∫ p, (BoundedContinuousFunction.const (Space d) (1 : ℝ)) p ∂μ := by
    refine ge_of_tendsto h3 (hU ?_)
    filter_upwards [h1, hM, hfin] with j hj1 hj2 hj3
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hj1.le.trans_eq hj2.symm)
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h4
  have h5 : 0 < μ.real Set.univ := (ENNReal.toReal_pos hc0.ne' hct).trans_le h4
  exact (ENNReal.toReal_pos_iff.1 h5).1

variable {L : ℝ} [Fact (0 < L)] {R : ℝ} {n : ℕ}

/-- The number of particles of a vector of a sector. -/
theorem tsum_occupation (ψ : sector d L n) :
    ∑' k : Mode d, ENNReal.ofReal (⟪(lp.single 2 n ψ : Fock d L),
      occupation L k (lp.single 2 n ψ)⟫_ℂ).re = n * ENNReal.ofReal (‖ψ‖ ^ 2) := by
  have h2 := H.tsum_tail_occupation ψ (-1)
  have h3 : ∀ k : Mode d, (-1 : ℝ) < ‖momentum L k‖ := fun k =>
    lt_of_lt_of_le (by norm_num) (norm_nonneg _)
  have h4 : ∑' k : Mode d, ENNReal.ofReal (⟪(lp.single 2 n ψ : Fock d L),
      occupation L k (lp.single 2 n ψ)⟫_ℂ).re = ∑' k : {k : Mode d // -1 < ‖momentum L k‖},
      ENNReal.ofReal (⟪(lp.single 2 n ψ : Fock d L),
        occupation L (k : Mode d) (lp.single 2 n ψ)⟫_ℂ).re := by
    rw [← (Equiv.subtypeUnivEquiv h3).tsum_eq]
    rfl
  rw [h4, h2]
  have h5 : ∀ K : Fin n → Mode d, (∑ j, if (-1 : ℝ) < ‖momentum L (K j)‖ then (1 : ℝ≥0∞) else 0) *
      ENNReal.ofReal (‖coeff (ψ : L2 d L n) K‖ ^ 2) =
      (n : ℝ≥0∞) * ENNReal.ofReal (‖coeff (ψ : L2 d L n) K‖ ^ 2) := by
    intro K
    congr 1
    rw [Finset.sum_congr rfl fun j _ => ite_eq_left (h3 (K j))]
    simp
  rw [tsum_congr h5, ENNReal.tsum_mul_left]
  congr 1
  have h6 : HasSum (fun K : Fin n → Mode d => ‖coeff (ψ : L2 d L n) K‖ ^ 2) (‖ψ‖ ^ 2) := by
    refine ((A.planeBasis d L n).hasSum_norm_inner_sq (ψ : L2 d L n)).congr_fun fun K => ?_
    rw [A.coeff_eq_inner]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun K => by positivity) h6.summable, h6.tsum_eq]

/-- **The mass is conserved** by the evolution. -/
theorem mass_evolve (Γ : DensityMatrix d L) (W : Interaction d R) (t t' : ℝ) :
    (Γ.evolve W t).momentumMeasure Set.univ = (Γ.evolve W t').momentumMeasure Set.univ := by
  obtain ⟨ι, _, v, hn, hv⟩ := exists_vec Γ
  have h : ∀ t, (Γ.evolve W t).momentumMeasure Set.univ = ∑' p : ι × ℕ,
      ENNReal.ofReal ((L ^ d)⁻¹) * (p.2 * ENNReal.ofReal (‖v p.1 p.2‖ ^ 2)) := by
    intro t
    have h1 := tsum_ev W hn hv (e := fun _ => 1) continuous_const t
    simp only [ENNReal.ofReal_one, lintegral_const, one_mul] at h1
    rw [← h1]
    refine tsum_congr fun p => ?_
    simp only [ev, ENNReal.ofReal_one, mul_one]
    rw [tsum_occupation, H.norm_sectorPropagator]
  rw [h t, h t']

/-- **The mass of a time average** is the mass of the averaged measure. -/
theorem mass_mix (κ : Measure ℝ) [IsProbabilityMeasure κ] (Γ : DensityMatrix d L)
    (W : Interaction d R) (t₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (mix κ Γ W).momentumMeasure Set.univ = Γ.averagedMeasure W t₀ τ Set.univ := by
  have hL : 0 < L := Fact.out
  have h1 : (mix κ Γ W).momentumMeasure Set.univ = (Γ.evolve W 0).momentumMeasure Set.univ := by
    have h := lintegral_momentumMeasure_mix κ Γ W (F := fun _ => 1) measurable_const
    simp only [lintegral_const, one_mul] at h
    rw [h, lintegral_congr fun t => mass_evolve Γ W t 0, lintegral_const, measure_univ (μ := κ), mul_one]
  have h2 : ∀ t, (Γ.evolve W t).momentumMeasure Set.univ = ENNReal.ofReal ((L ^ d)⁻¹) *
      ∑' k, ENNReal.ofReal ((Γ.evolve W t).N k) := fun t => by
    have h := lintegral_momentumMeasure (Γ.evolve W t) (e := fun _ => 1) continuous_const
    simpa only [ENNReal.ofReal_one, lintegral_const, one_mul, mul_one] using h
  have hm : ∀ k, Measurable fun t => ENNReal.ofReal ((Γ.evolve W t).N k) := fun k =>
    (continuous_N_evolve Γ W k).measurable.ennreal_ofReal
  have h3 : Γ.averagedMeasure W t₀ τ Set.univ = ENNReal.ofReal τ⁻¹ *
      ∫⁻ t in Set.Icc t₀ (t₀ + τ), (Γ.evolve W t).momentumMeasure Set.univ := by
    simp_rw [h2]
    rw [lintegral_const_mul _ (Measurable.tsum hm), lintegral_tsum fun k => (hm k).aemeasurable,
      DensityMatrix.averagedMeasure, smul_apply, Measure.sum_apply _ MeasurableSet.univ,
      smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv]
    congr 1
    refine tsum_congr fun k => ?_
    rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [h1, h3, lintegral_congr fun t => mass_evolve Γ W t 0, setLIntegral_const, Real.volume_Icc,
    add_sub_cancel_left, mul_comm (((Γ.evolve W 0).momentumMeasure) Set.univ), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hτ.ne', ENNReal.ofReal_one, one_mul]

end NYMomentum.E

end
