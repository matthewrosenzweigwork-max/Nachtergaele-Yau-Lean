module

public import NYMomentum.Lib.I.SemiLimit
public import NYMomentum.Lib.I.Evolve
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The momentum distribution of the free gas in the semiclassical limit

Lattice sums over the momenta are integrals of step functions; dominated convergence and the
pointwise limit `tendsto_N` give (e:freelim).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {βs : ℝ}

theorem N_nonneg (Γ : DensityMatrix d L) (k : Mode d) : 0 ≤ Γ.N k := by
  obtain ⟨γ, hγ⟩ := exists_oneParticle Γ
  rw [N_eq_re_inner hγ]
  exact ((ContinuousLinearMap.isPositive_iff_complex γ).1 (oneParticle_isPositive hγ) _).2.trans_eq
    (inner_re_symm (𝕜 := ℂ) _ _)

theorem N_le_one (Γ : DensityMatrix d L) (k : Mode d) : Γ.N k ≤ 1 := by
  refine (Complex.re_le_norm (ev Γ (occupation L k))).trans ((norm_ev_le Γ _).trans ?_)
  exact norm_occupation_le k

/-- The lattice momentum below `p`. -/
@[expose] noncomputable def fl (L : ℝ) (p : Space d) : Mode d := fun i => ⌊p.ofLp i * (L / (2 * Real.pi))⌋

theorem measurable_fl (L : ℝ) : Measurable (fl (d := d) L) := by
  refine Measurable.of_eval fun i => ?_
  have h : Measurable fun p : Space d => p.ofLp i * (L / (2 * Real.pi)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).mul_const _
  exact h.floor

theorem volume_fl_preimage (k : Mode d) :
    volume (fl L ⁻¹' {k}) = ENNReal.ofReal ((2 * Real.pi / L) ^ d) := by
  have hL : 0 < L := Fact.out
  have hπ := Real.pi_pos
  have h1 : fl L ⁻¹' {k} = (WithLp.ofLp : Space d → Fin d → ℝ) ⁻¹'
      (Set.univ.pi fun i => Set.Ico (2 * Real.pi / L * k i) (2 * Real.pi / L * (k i + 1))) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Ico]
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [fl, Int.floor_eq_iff]
    have e1 (a : ℝ) : 2 * Real.pi / L * a ≤ p.ofLp i ↔ a ≤ p.ofLp i * (L / (2 * Real.pi)) := by
      have : 2 * Real.pi / L * (p.ofLp i * (L / (2 * Real.pi))) = p.ofLp i := by field_simp
      rw [← mul_le_mul_iff_right₀ (show 0 < 2 * Real.pi / L by positivity) (b := a), this]
    have e2 (a : ℝ) : p.ofLp i < 2 * Real.pi / L * a ↔ p.ofLp i * (L / (2 * Real.pi)) < a := by
      rw [← not_le, e1, not_le]
    rw [e1, e2]
  have h2 : MeasurableSet (Set.univ.pi fun i =>
      Set.Ico (2 * Real.pi / L * (k i : ℝ)) (2 * Real.pi / L * (k i + 1))) :=
    MeasurableSet.univ_pi fun i => measurableSet_Ico
  rw [h1, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage h2.nullMeasurableSet,
    volume_pi_pi]
  have h3 (i : Fin d) : volume (Set.Ico (2 * Real.pi / L * (k i : ℝ)) (2 * Real.pi / L * (k i + 1))) =
      ENNReal.ofReal (2 * Real.pi / L) := by
    rw [Real.volume_Ico]; congr 1; ring
  simp only [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- A lattice sum is the integral of a step function. -/
theorem lintegral_fl (F : Mode d → ℝ≥0∞) :
    ∫⁻ p : Space d, F (fl L p) = ENNReal.ofReal ((2 * Real.pi / L) ^ d) * ∑' k, F k := by
  rw [← lintegral_map (measurable_of_countable F) (measurable_fl L), lintegral_countable',
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [Measure.map_apply (measurable_fl L) (measurableSet_singleton k), volume_fl_preimage, mul_comm]

theorem abs_sub_momentum_fl (p : Space d) (i : Fin d) :
    |p.ofLp i - (momentum L (fl L p)).ofLp i| ≤ 2 * Real.pi / L := by
  have hL : 0 < L := Fact.out
  have hπ := Real.pi_pos
  set x := p.ofLp i * (L / (2 * Real.pi))
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 : p.ofLp i = 2 * Real.pi / L * x := by
    change _ = 2 * Real.pi / L * (p.ofLp i * (L / (2 * Real.pi))); field_simp
  have h4 : 0 < 2 * Real.pi / L := by positivity
  change |p.ofLp i - 2 * Real.pi / L * ((⌊x⌋ : ℤ) : ℝ)| ≤ _
  rw [h3, ← mul_sub, abs_mul, abs_of_pos h4]
  refine mul_le_of_le_one_right h4.le ?_
  rw [abs_le]; constructor <;> linarith

theorem norm_sub_momentum_fl (p : Space d) :
    ‖p - momentum L (fl L p)‖ ≤ (d + 1) * (2 * Real.pi / L) := by
  have hL : 0 < L := Fact.out
  have hπ := Real.pi_pos
  have h4 : 0 < 2 * Real.pi / L := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  have h1 : ∀ i ∈ Finset.univ, (p - momentum L (fl L p)).ofLp i ^ 2 ≤ (2 * Real.pi / L) ^ 2 := by
    intro i _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_momentum_fl p i) 2
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : (0 : ℝ) ≤ d := by positivity
  nlinarith

/-- Integrals against the momentum distribution. -/
theorem lintegral_momentumMeasure (Γ : DensityMatrix d L) {f : Space d → ℝ≥0∞} (hf : Measurable f)
    {S : Set (Space d)} (hS : MeasurableSet S) :
    ∫⁻ p in S, f p ∂Γ.momentumMeasure = ENNReal.ofReal ((L ^ d)⁻¹) *
      ∑' k, S.indicator f (momentum L k) * ENNReal.ofReal (Γ.N k) := by
  rw [← lintegral_indicator hS, DensityMatrix.momentumMeasure, lintegral_smul_measure,
    lintegral_sum_measure, smul_eq_mul]
  congr 1
  refine tsum_congr fun k => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (hf.indicator hS), smul_eq_mul, mul_comm]

/-- The limiting momentum density of the free gas. -/
@[expose] noncomputable def freeDens (m : Multipliers d 1 βs) (p : Space d) : ℝ :=
  ∫ X : Torus d 1, 1 / (1 + Real.exp (symbolK m X p))

theorem isProb_torus : IsProbabilityMeasure (volume : Measure (Torus d 1)) := ⟨by
  rw [volume_pi, Measure.pi_univ]; simp⟩

theorem measurable_symbolK_uncurry (m : Multipliers d 1 βs) :
    Measurable fun z : Space d × Torus d 1 => symbolK m z.2 z.1 := by
  unfold symbolK
  have hs : Measurable fun z : Space d × Torus d 1 => z.2 := measurable_snd
  have h1 : Measurable fun z : Space d × Torus d 1 => m.ζ z.2 := m.meas.1.comp hs
  have h2 : Measurable fun z : Space d × Torus d 1 => m.ξ z.2 := m.meas.2.1.comp hs
  have h3 : Measurable fun z : Space d × Torus d 1 => m.β z.2 := m.meas.2.2.comp hs
  have h4 : Measurable fun z : Space d × Torus d 1 => z.1 := measurable_fst
  exact (((h3.div_const 2).mul (h4.norm.pow_const 2)).sub (h2.inner h4)).sub h1

theorem measurable_freeDens (m : Multipliers d 1 βs) : Measurable (freeDens m) := by
  have := isProb_torus (d := d)
  have h : StronglyMeasurable fun z : Space d × Torus d 1 =>
      1 / (1 + Real.exp (symbolK m z.2 z.1)) :=
    ((((measurable_symbolK_uncurry m).exp).const_add 1).const_div 1).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem fermi_mem (x : ℝ) : 0 ≤ 1 / (1 + Real.exp x) ∧ 1 / (1 + Real.exp x) ≤ 1 := by
  have := Real.exp_pos x
  exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

theorem freeDens_nonneg (m : Multipliers d 1 βs) (p : Space d) : 0 ≤ freeDens m p :=
  integral_nonneg fun _ => (fermi_mem _).1

theorem freeDens_le_one (m : Multipliers d 1 βs) (p : Space d) : freeDens m p ≤ 1 := by
  have := isProb_torus (d := d)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun X => ?_)).trans (by simp)
  rw [Real.norm_eq_abs, abs_of_nonneg (fermi_mem _).1]
  exact (fermi_mem _).2

/-- (e:freelim) without the evolution, as a lower integral. -/
theorem tendsto_lintegral_momentumMeasure (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hd : 1 ≤ d)
    (hL : Tendsto Ls atTop atTop) (hβ : 0 < βs) (m : Multipliers d 1 βs)
    (Γ : ∀ j, DensityMatrix d (Ls j))
    (hΓ : ∀ j, IsLocalGibbs hβ (freeInteraction d) (m.scale (Ls j)) (Γ j)) {K c : ℝ}
    (hK : 0 < K) (hc : 0 < c) :
    Tendsto (fun j => ∫⁻ p in {p | ‖p‖ ≤ K}, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2))
        ∂(Γ j).momentumMeasure) atTop
      (𝓝 (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) * ∫⁻ p in {p : Space d | ‖p‖ ≤ K},
        ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2) * freeDens m p))) := by
  have hπ := Real.pi_pos
  set S : Set (Space d) := {p | ‖p‖ ≤ K} with hSdef
  have hS : MeasurableSet S := measurableSet_le measurable_norm measurable_const
  set f : Space d → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) with hf
  have hfc : Continuous f := ENNReal.continuous_ofReal.comp (by fun_prop)
  set F : ∀ j, Mode d → ℝ≥0∞ := fun j k =>
    S.indicator f (momentum (Ls j) k) * ENNReal.ofReal ((Γ j).N k) with hF
  have e1 (j : ℕ) : ∫⁻ p in S, f p ∂(Γ j).momentumMeasure =
      ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) * ∫⁻ p : Space d, F j (fl (Ls j) p) := by
    have hLj : 0 < Ls j := Fact.out
    rw [lintegral_momentumMeasure _ hfc.measurable hS, lintegral_fl, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [div_pow]; field_simp
  simp only [e1]
  refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
  rw [← lintegral_indicator hS]
  set R := K + (d + 1) * (2 * Real.pi) with hR
  refine tendsto_lintegral_filter_of_dominated_convergence
    ((Metric.closedBall (0 : Space d) R).indicator fun _ => ENNReal.ofReal (Real.exp (c * K ^ 2)))
    (.of_forall fun j => (measurable_of_countable (F j)).comp (measurable_fl _)) ?_ ?_ ?_
  · filter_upwards [hL.eventually_ge_atTop 1] with j hj
    refine .of_forall fun p => ?_
    by_cases hp : momentum (Ls j) (fl (Ls j) p) ∈ S
    · have h1 : p ∈ Metric.closedBall (0 : Space d) R := by
        rw [mem_closedBall_zero_iff]
        have h2 := norm_sub_momentum_fl (L := Ls j) p
        have h3 : 2 * Real.pi / Ls j ≤ 2 * Real.pi := div_le_self (by positivity) hj
        have h4 : ((d : ℝ) + 1) * (2 * Real.pi / Ls j) ≤ (d + 1) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have h5 : ‖p‖ ≤ ‖p - momentum (Ls j) (fl (Ls j) p)‖ + ‖momentum (Ls j) (fl (Ls j) p)‖ := by
          simpa using norm_add_le (p - momentum (Ls j) (fl (Ls j) p)) (momentum (Ls j) (fl (Ls j) p))
        have h6 : ‖momentum (Ls j) (fl (Ls j) p)‖ ≤ K := hp
        linarith
      rw [hF, Set.indicator_of_mem h1]
      simp only
      rw [Set.indicator_of_mem hp, hf]
      simp only
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_of_le_one_right (Real.exp_pos _).le (N_le_one _ _)).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc.le))
      exact pow_le_pow_left₀ (norm_nonneg _) hp 2
    · rw [hF]; simp only
      rw [Set.indicator_of_notMem hp, zero_mul]; exact zero_le
  · rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  · have hsph : ∀ᵐ p : Space d, ‖p‖ ≠ K := by
      have h1 := Measure.addHaar_sphere_of_ne_zero (volume : Measure (Space d)) 0 hK.ne'
      rw [ae_iff]
      refine measure_mono_null (fun p hp => ?_) h1
      simpa using hp
    filter_upwards [hsph] with p hp
    have hconv : Tendsto (fun j => momentum (Ls j) (fl (Ls j) p)) atTop (𝓝 p) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (fun j => ((d : ℝ) + 1) * (2 * Real.pi / Ls j)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop hL).const_mul ((d : ℝ) + 1)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h1
      rw [norm_sub_rev]; exact norm_sub_momentum_fl p
    have hN := tendsto_N Ls hd hL hβ m Γ hΓ (fun j => fl (Ls j) p) hconv
    have hN' := (ENNReal.continuous_ofReal.tendsto _).comp hN
    have hf' := (hfc.tendsto p).comp hconv
    have hnorm := hconv.norm
    rcases lt_or_gt_of_ne hp with h | h
    · have hpS : p ∈ S := h.le
      rw [Set.indicator_of_mem hpS, ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine (ENNReal.Tendsto.mul hf' (Or.inr ENNReal.ofReal_ne_top) hN'
        (Or.inr ENNReal.ofReal_ne_top)).congr' ?_
      filter_upwards [hnorm.eventually_lt_const h] with j hj
      have hjS : momentum (Ls j) (fl (Ls j) p) ∈ S := le_of_lt hj
      rw [hF]; simp only
      rw [Set.indicator_of_mem hjS]
      rfl
    · have hpS : p ∉ S := not_le.2 h
      rw [Set.indicator_of_notMem hpS]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnorm.eventually_const_lt h] with j hj
      have hjS : momentum (Ls j) (fl (Ls j) p) ∉ S := not_le.2 hj
      rw [hF]; simp only
      rw [Set.indicator_of_notMem hjS, zero_mul]

/-- The limit in (e:freelim) as an integral of real functions. -/
theorem freelim_eq (m : Multipliers d 1 βs) {K c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * ∫ p in {p : Space d | ‖p‖ ≤ K}, ∫ X : Torus d 1,
        Real.exp (c * ‖p‖ ^ 2) / (1 + Real.exp (symbolK m X p))) =
      ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) * ∫⁻ p in {p : Space d | ‖p‖ ≤ K},
        ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2) * freeDens m p) := by
  have hπ := Real.pi_pos
  have hS : MeasurableSet {p : Space d | ‖p‖ ≤ K} :=
    measurableSet_le measurable_norm measurable_const
  have h1 (p : Space d) : ∫ X : Torus d 1, Real.exp (c * ‖p‖ ^ 2) / (1 + Real.exp (symbolK m X p)) =
      Real.exp (c * ‖p‖ ^ 2) * freeDens m p := by
    rw [freeDens, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun X => by simp only; rw [mul_one_div])
  simp only [h1]
  rw [ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hmeas : Measurable fun p : Space d => Real.exp (c * ‖p‖ ^ 2) * freeDens m p :=
    ((measurable_norm.pow_const 2).const_mul c).exp.mul (measurable_freeDens m)
  refine ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun p =>
    mul_nonneg (Real.exp_pos _).le (freeDens_nonneg m p))
  have hfin : volume {p : Space d | ‖p‖ ≤ K} < ∞ := by
    have : {p : Space d | ‖p‖ ≤ K} = Metric.closedBall 0 K := by ext p; simp
    rw [this]; exact measure_closedBall_lt_top
  refine IntegrableOn.of_bound hfin hmeas.aestronglyMeasurable (Real.exp (c * K ^ 2)) ?_
  refine (ae_restrict_iff' hS).2 (.of_forall fun p hp => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (freeDens_nonneg m p))]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (freeDens_le_one m p)).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc.le))
  exact pow_le_pow_left₀ (norm_nonneg _) hp 2

/-- The limiting momentum density has Gaussian decay. -/
theorem lintegral_freeDens_lt_top (m : Multipliers d 1 βs) {c : ℝ}
    (hc : c < βs / 2) :
    ∫⁻ p : Space d, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2) * freeDens m p) < ∞ := by
  have := isProb_torus (d := d)
  obtain ⟨Cm, hC⟩ := m.bdd
  set δ := (βs / 2 - c) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  set A := Real.exp (Cm ^ 2 / (4 * δ) + Cm) with hA
  have h1 (p : Space d) : Real.exp (c * ‖p‖ ^ 2) * freeDens m p ≤ A * Real.exp (-δ * ‖p‖ ^ 2) := by
    have h2 : freeDens m p ≤ Real.exp (-(βs / 2 * ‖p‖ ^ 2 - Cm * ‖p‖ - Cm)) := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C :=
        Real.exp (-(βs / 2 * ‖p‖ ^ 2 - Cm * ‖p‖ - Cm))) ?_).trans (by simp)
      filter_upwards [hC, m.lower] with X hX hl
      obtain ⟨a1, a2, -⟩ := hX
      rw [Real.norm_eq_abs, abs_of_nonneg (fermi_mem _).1]
      have b1 : ⟪m.ξ X, p⟫_ℝ ≤ Cm * ‖p‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right a2 (norm_nonneg _))
      have b2 : βs / 2 * ‖p‖ ^ 2 ≤ m.β X / 2 * ‖p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have b3 := (abs_le.1 a1).2
      have b4 : 1 / (1 + Real.exp (symbolK m X p)) ≤ Real.exp (-symbolK m X p) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)
      refine b4.trans (Real.exp_le_exp.2 ?_)
      rw [symbolK]
      linarith
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
    rw [hA, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : Cm ^ 2 / (4 * δ) + δ * ‖p‖ ^ 2 - Cm * ‖p‖ = (2 * δ * ‖p‖ - Cm) ^ 2 / (4 * δ) := by
      field_simp; ring
    have h4 : 0 ≤ (2 * δ * ‖p‖ - Cm) ^ 2 / (4 * δ) := by positivity
    have h5 : βs / 2 * ‖p‖ ^ 2 = c * ‖p‖ ^ 2 + 2 * (δ * ‖p‖ ^ 2) := by rw [hδ]; ring
    linarith
  refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (h1 p)).trans_lt ?_
  have h6 : Integrable fun p : Space d => A * Real.exp (-δ * ‖p‖ ^ 2) := by
    have h7 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space d) (b := (δ : ℂ))
      (by simpa using hδ0) 0 0).norm
    refine (h7.const_mul A).congr (.of_forall fun p => ?_)
    simp [Complex.norm_exp, ← Complex.ofReal_pow]
  exact h6.lintegral_lt_top

end NYMomentum.I

end
