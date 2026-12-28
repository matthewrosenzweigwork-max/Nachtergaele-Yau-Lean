module

public import NYMomentum.Lib.H.Dimension
public import NYMomentum.Lib.H.SectorBound

/-!
# No exponential decay of the tail along a subsequence

(tex 1312-1323) From the two-time property: `e^{bM} R_t(M) → ∞` for every `b > 0`, outside a set of
times of Hausdorff dimension zero, and after integration over any set of positive measure.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The exceptional set of times. -/
@[expose] def badTimes (W : Interaction d R) (ψ : sector d L n) : Set ℝ :=
  ⋃ p : ℕ × ℕ, {t : ℝ | t ∈ Set.Icc (-(p.2 : ℝ)) p.2 ∧ ∃ᶠ m : ℕ in atTop,
      highMass (sectorPropagator W n t ψ : L2 d L n) m ≤
        ENNReal.ofReal (Real.exp (-(1 / ((p.1 : ℝ) + 1)) * m) ^ 2)}

theorem dimH_badTimes {W : Interaction d R} {ψ : sector d L n} (h : TwoTimes W ψ) :
    dimH (badTimes W ψ) = 0 := by
  rw [badTimes, dimH_iUnion]
  simp only [dimH_limsup_of_two h (show (0 : ℝ) < 1 / (((_ : ℕ × ℕ).1 : ℝ) + 1) by positivity),
    ciSup_const]

/-- Outside the exceptional set the mass outside the cutoff beats every exponential. -/
theorem tendsto_highMass_of_notMem {W : Interaction d R} {ψ : sector d L n} {t : ℝ}
    (ht : t ∉ badTimes W ψ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) *
      highMass (sectorPropagator W n t ψ : L2 d L n) M) atTop (𝓝 ∞) := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hb)
  obtain ⟨k, hk⟩ := exists_nat_ge |t|
  set c : ℝ := 1 / ((j : ℝ) + 1) with hc
  have h1 : ∀ᶠ m : ℕ in atTop, ENNReal.ofReal (Real.exp (-c * m) ^ 2) <
      highMass (sectorPropagator W n t ψ : L2 d L n) m := by
    by_contra hf
    refine ht (Set.mem_iUnion.2 ⟨(j, k), abs_le.1 hk, ?_⟩)
    rw [not_eventually] at hf
    exact hf.mono fun m hm => not_lt.1 hm
  have hbc : 0 < b - 2 * c := by linarith
  have h2 : Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp ((b - 2 * c) * M - 2 * c)))
      atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp
      (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hbc)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => le_top)
  filter_upwards [(tendsto_nat_ceil_atTop (α := ℝ)).eventually h1, eventually_ge_atTop 0]
    with M hM hM0
  have h3 : (⌈M⌉₊ : ℝ) ≤ M + 1 := (Nat.ceil_lt_add_one hM0).le
  have hc0 : 0 ≤ c := by positivity
  calc ENNReal.ofReal (Real.exp ((b - 2 * c) * M - 2 * c))
      ≤ ENNReal.ofReal (Real.exp (b * M)) * ENNReal.ofReal (Real.exp (-c * ⌈M⌉₊) ^ 2) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_natCast_mul, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        push_cast
        nlinarith
    _ ≤ _ := by
        gcongr
        exact hM.le.trans (highMass_antitone _ (Nat.le_ceil M))

theorem tendsto_mul_top {lam : ℝ} (hl : 0 < lam) {f g : ℝ → ℝ≥0∞} {b : ℝ}
    (hf : Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * f M) atTop (𝓝 ∞))
    (h : ∀ M, ENNReal.ofReal lam * f M ≤ g M) :
    Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * g M) atTop (𝓝 ∞) := by
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal lam) hf (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.mul_top (by simpa using hl)] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun M => ?_)
    fun _ => le_top
  dsimp only
  rw [mul_left_comm]
  gcongr
  exact h M

/-- Integration over a set of positive measure, by Fatou's lemma. -/
theorem tendsto_lintegral_highMass {W : Interaction d R} {ψ : sector d L n} (h : TwoTimes W ψ)
    {A : Set ℝ} (hA : 0 < volume A) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ t in A, highMass (sectorPropagator W n t ψ : L2 d L n) M) atTop (𝓝 ∞) := by
  have hm (M : ℝ) : Measurable fun t => highMass (sectorPropagator W n t ψ : L2 d L n) M :=
    (continuous_highMass_evolve W ψ M).measurable
  have h0 : volume (badTimes W ψ) = 0 := by
    rw [← hausdorffMeasure_real]
    refine hausdorffMeasure_of_dimH_lt (d := 1) ?_
    rw [dimH_badTimes h]; simp
  have hae : ∀ᵐ t ∂volume.restrict A, t ∉ badTimes W ψ :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 h0)
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have h1 : ∞ ≤ liminf (fun i => ∫⁻ t in A, ENNReal.ofReal (Real.exp (b * u i)) *
      highMass (sectorPropagator W n t ψ : L2 d L n) (u i)) atTop := by
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le fun i => (hm (u i)).const_mul _)
    rw [lintegral_congr_ae (g := fun _ => ∞)]
    · rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hA.ne']
    · filter_upwards [hae] with t ht
      exact ((tendsto_highMass_of_notMem ht hb).comp hu).liminf_eq
  have h2 := tendsto_of_le_liminf_of_limsup_le h1 le_top
  refine h2.congr fun i => ?_
  rw [lintegral_const_mul _ (hm (u i))]
  rfl

/-- `th:time(ii)` from the two-time property. -/
theorem time_ii_of_two (W : Interaction d R) (Γ : DensityMatrix d L)
    (h2 : 0 < Γ.prob {n | 2 ≤ n})
    (two : ∀ n, 2 ≤ n → ∀ ψ : sector d L n, ‖ψ‖ = 1 → TwoTimes W ψ) :
    (∃ E : Set ℝ, dimH E = 0 ∧ ∀ t ∉ E, ∀ b > 0,
      Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop (𝓝 ∞)) ∧
    (∀ A : Set ℝ, MeasurableSet A → 0 < volume A → ∀ b > 0,
      Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * ∫⁻ t in A, (Γ.evolve W t).tail M)
        atTop (𝓝 ∞)) := by
  obtain ⟨n, hn, ψ, hψ, lam, hl, hbd⟩ := exists_sector_bound (R := R) Γ h2
  have h := two n hn ψ hψ
  refine ⟨⟨badTimes W ψ, dimH_badTimes h, fun t ht b hb =>
    tendsto_mul_top hl (tendsto_highMass_of_notMem ht hb) (hbd W t)⟩, fun A _ hA b hb =>
    tendsto_mul_top hl (tendsto_lintegral_highMass h hA hb) fun M => ?_⟩
  rw [← lintegral_const_mul _ (continuous_highMass_evolve W ψ M).measurable]
  exact lintegral_mono fun t => hbd W t M

/-- The stationary case of `th:time(ii)` from the two-time property. -/
theorem time_ii_stationary_of_two (W : Interaction d R) (Γ : DensityMatrix d L)
    (hs : ∀ t, Γ.evolve W t = Γ) (h2 : 0 < Γ.prob {n | 2 ≤ n})
    (two : ∀ n, 2 ≤ n → ∀ ψ : sector d L n, ‖ψ‖ = 1 → TwoTimes W ψ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * Γ.tail M) atTop (𝓝 ∞) := by
  obtain ⟨⟨E, hE, h⟩, -⟩ := time_ii_of_two W Γ h2 two
  obtain ⟨t, ht⟩ : ∃ t, t ∉ E := by
    by_contra! hall
    rw [Set.eq_univ_of_forall hall, Real.dimH_univ] at hE
    exact one_ne_zero hE
  have h3 := h t ht b hb
  rwa [hs t] at h3

end NYMomentum.H

end
