module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import NYMomentum.Defs.CutBlowUp
public import NYMomentum.Defs.LimitsBlowUp
public import NYMomentum.Defs.TailBlowUp
public import NYMomentum.Defs.TightDense

/-!
# Weak limits of tight sequences of measures

Extraction of weakly convergent subsequences from a sequence satisfying `TightDense`, and lower semicontinuity of integrals of nonnegative continuous
functions along weakly convergent sequences (tex 1888-1903).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

public section

namespace NYMomentum.F

variable {d : ℕ}

/-- `TightDense` passes to subsequences. -/
theorem tightDense_comp {μ : ℕ → Measure (Space d)} (h : TightDense μ) {s : ℕ → ℕ} (hs : StrictMono s) :
    TightDense fun j => μ (s j) := by
  have hle : map s atTop ≤ atTop := hs.tendsto_atTop
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨J, hJ⟩ := h.tight
    refine ⟨J, hJ.subset ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨s j, le_trans (Set.mem_Ici.1 hj) (hs.id_le j), rfl⟩
  · refine h.lower.trans_le ?_
    exact liminf_le_liminf_of_le (u := fun j => μ j Set.univ) hle
  · refine lt_of_le_of_lt ?_ h.upper
    exact limsup_le_limsup_of_le (u := fun j => μ j Set.univ) hle

/-- A sequence of measures as in t:large has a weakly convergent subsequence with finite limit. -/
theorem exists_weak_limit {μ : ℕ → Measure (Space d)} (h : TightDense μ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ ν : Measure (Space d), IsFiniteMeasure ν ∧
      ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂μ (s j)) atTop (𝓝 (∫ p, f p ∂ν)) := by
  classical
  obtain ⟨J, hJ⟩ := h.tight
  obtain ⟨c, hc0, hc⟩ := exists_between h.lower
  obtain ⟨C, hC, hCt⟩ := exists_between h.upper
  have hev : ∀ᶠ j in atTop, c < μ j Set.univ ∧ μ j Set.univ < C ∧ J ≤ j :=
    (eventually_lt_of_lt_liminf hc).and ((eventually_lt_of_limsup_lt hC).and (eventually_ge_atTop J))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  -- normalized measures
  have hpos : ∀ j, μ (N + j) Set.univ ≠ 0 := fun j => (hc0.trans (hN _ (Nat.le_add_right _ _)).1).ne'
  have hfin : ∀ j, μ (N + j) Set.univ ≠ ∞ := fun j => ((hN _ (Nat.le_add_right _ _)).2.1.trans hCt).ne
  let P : ℕ → ProbabilityMeasure (Space d) := fun j =>
    ⟨(μ (N + j) Set.univ)⁻¹ • μ (N + j), ⟨by
      simp [ENNReal.inv_mul_cancel (hpos j) (hfin j)]⟩⟩
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure (Space d)) : Measure (Space d)) | μ ∈ Set.range P} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hJ ⊢
    intro ε hε
    obtain ⟨K, hK, hKε⟩ := hJ (ε * c) (ENNReal.mul_pos hε.ne' hc0.ne')
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have h1 := hKε (μ (N + j)) ⟨N + j, (hN _ (Nat.le_add_right _ _)).2.2, rfl⟩
    have hct : c ≠ ∞ := (((hN _ (Nat.le_add_right N 0)).1.trans (hN _ (Nat.le_add_right N 0)).2.1).trans hCt).ne
    calc (μ (N + j) Set.univ)⁻¹ * μ (N + j) Kᶜ ≤ c⁻¹ * (ε * c) := by
          gcongr
          exact (hN _ (Nat.le_add_right _ _)).1.le
      _ = ε := by rw [mul_comm ε c, ← mul_assoc, ENNReal.inv_mul_cancel hc0.ne' hct, one_mul]
  have hcomp := isCompact_closure_of_isTightMeasureSet hT
  obtain ⟨Q, -, t, ht, hQ⟩ := hcomp.tendsto_subseq (fun j => subset_closure (Set.mem_range_self (f := P) j))
  -- masses
  have hCi : ∀ j, (μ (N + t j)).real Set.univ ∈ Set.Icc (0 : ℝ) C.toReal := fun j =>
    ⟨measureReal_nonneg, ENNReal.toReal_mono hCt.ne (hN _ (Nat.le_add_right _ _)).2.1.le⟩
  obtain ⟨m, hm, u, hu, hmu⟩ := isCompact_Icc.tendsto_subseq hCi
  refine ⟨fun j => N + t (u j), fun a b hab => Nat.add_lt_add_left (ht (hu hab)) N,
    ENNReal.ofReal m • (Q : Measure (Space d)), ?_, fun f => ?_⟩
  · exact ⟨by simp⟩
  · have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (hQ.comp hu.tendsto_atTop)) f
    have h2 := hmu.mul h1
    rw [integral_smul_measure, ENNReal.toReal_ofReal hm.1, smul_eq_mul]
    refine h2.congr fun j => ?_
    have e : ((P ((t ∘ u) j) : ProbabilityMeasure (Space d)) : Measure (Space d)) =
      (μ (N + t (u j)) Set.univ)⁻¹ • μ (N + t (u j)) := rfl
    simp only [Function.comp_apply] at e ⊢
    rw [e, integral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.toReal_inv, measureReal_def,
      mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨hpos _, hfin _⟩), one_mul]

/-- Fatou's lemma for weak convergence: a nonnegative continuous function `g` satisfies `∫ g dν ≤ C` if the truncated integrals of `g` over balls whose
radii tend to infinity are at most `C` along a weakly convergent sequence (tex 1892-1903). -/
theorem lintegral_le_of_weak {μ : ℕ → Measure (Space d)} {ν : Measure (Space d)} [IsFiniteMeasure ν]
    (hw : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂μ j) atTop (𝓝 (∫ p, f p ∂ν)))
    (hfin : ∀ᶠ j in atTop, IsFiniteMeasure (μ j))
    {g : Space d → ℝ} (hg : Continuous g) (hg0 : ∀ p, 0 ≤ g p) {M : ℕ → ℝ} (hM : Tendsto M atTop atTop)
    {C : ℝ≥0∞} (hC : ∃ᶠ j in atTop, ∫⁻ p in {p | ‖p‖ ≤ M j}, ENNReal.ofReal (g p) ∂μ j ≤ C) :
    ∫⁻ p, ENNReal.ofReal (g p) ∂ν ≤ C := by
  -- cutoffs
  let χ : ℕ → Space d → ℝ := fun n p => max 0 (min 1 (n + 1 - ‖p‖))
  have hχc : ∀ n, Continuous (χ n) := fun n => by fun_prop
  have hχ0 : ∀ n p, 0 ≤ χ n p := fun n p => le_max_left _ _
  have hχ1 : ∀ n p, χ n p ≤ 1 := fun n p => max_le zero_le_one (min_le_left _ _)
  have hχs : ∀ (n : ℕ) p, (n : ℝ) + 1 ≤ ‖p‖ → χ n p = 0 := fun n p hp =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hχe : ∀ (n : ℕ) (p : Space d), ‖p‖ ≤ n → χ n p = 1 := fun n p hp => by
    have : min 1 ((n : ℝ) + 1 - ‖p‖) = 1 := min_eq_left (by linarith)
    simp [χ, this]
  -- bounded continuous truncations
  have hb : ∀ n, ∃ B, ∀ p, ‖χ n p * g p‖ ≤ B := by
    intro n
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space d) (n + 1)).exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max B 0, fun p => ?_⟩
    by_cases hp : ‖p‖ ≤ n + 1
    · rw [norm_mul, Real.norm_of_nonneg (hχ0 n p)]
      calc χ n p * ‖g p‖ ≤ 1 * ‖g p‖ := by gcongr; exact hχ1 n p
        _ ≤ max B 0 := by rw [one_mul]; exact (hB p (by simpa using hp)).trans (le_max_left _ _)
    · rw [hχs n p (not_le.1 hp).le, zero_mul, norm_zero]; exact le_max_right _ _
  have key : ∀ n, ∫⁻ p, ENNReal.ofReal (χ n p * g p) ∂ν ≤ C := by
    intro n
    obtain ⟨B, hB⟩ := hb n
    let f : Space d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun p => χ n p * g p) ((hχc n).mul hg) B hB
    have hf0 : ∀ p, 0 ≤ f p := fun p => mul_nonneg (hχ0 n p) (hg0 p)
    have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (hw f)
    have e : ∀ (κ : Measure (Space d)) [IsFiniteMeasure κ], ENNReal.ofReal (∫ p, f p ∂κ) =
        ∫⁻ p, ENNReal.ofReal (χ n p * g p) ∂κ := fun κ _ =>
      ofReal_integral_eq_lintegral_ofReal (f.integrable κ) (Eventually.of_forall hf0)
    rw [← e ν]
    refine le_of_tendsto_of_frequently h1 ?_
    refine (hC.and_eventually (hfin.and (hM.eventually_ge_atTop ((n : ℝ) + 1)))).mono ?_
    rintro j ⟨hj, hjf, hjM⟩
    rw [Function.comp_apply, e (μ j)]
    refine le_trans ?_ hj
    rw [← lintegral_indicator (measurableSet_le measurable_norm measurable_const)]
    refine lintegral_mono fun p => ?_
    by_cases hp : ‖p‖ ≤ M j
    · rw [Set.indicator_of_mem (by exact hp)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc χ n p * g p ≤ 1 * g p := by gcongr; exacts [hg0 p, hχ1 n p]
        _ = g p := one_mul _
    · rw [hχs n p (hjM.trans (not_le.1 hp).le), zero_mul, ENNReal.ofReal_zero]; exact zero_le
  have hlim : ∀ p, Tendsto (fun n => ENNReal.ofReal (χ n p * g p)) atTop (𝓝 (ENNReal.ofReal (g p))) := by
    intro p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖p‖] with n hn
    rw [hχe n p hn, one_mul]
  calc ∫⁻ p, ENNReal.ofReal (g p) ∂ν = ∫⁻ p, liminf (fun n => ENNReal.ofReal (χ n p * g p)) atTop ∂ν :=
        lintegral_congr fun p => (hlim p).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ p, ENNReal.ofReal (χ n p * g p) ∂ν) atTop :=
        lintegral_liminf_le fun n => (((hχc n).mul hg).measurable).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall key)

/-- The masses of a sequence as in t:large are eventually finite. -/
theorem eventually_isFiniteMeasure {μ : ℕ → Measure (Space d)} (h : TightDense μ) :
    ∀ᶠ j in atTop, IsFiniteMeasure (μ j) :=
  (eventually_lt_of_limsup_lt h.upper).mono fun _ hj => ⟨hj⟩

end NYMomentum.F

end
