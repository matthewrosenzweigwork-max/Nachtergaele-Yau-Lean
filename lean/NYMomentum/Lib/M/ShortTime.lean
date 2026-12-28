module

public import NYMomentum.Defs.DensityMatrixAveragedMeasure
public import NYMomentum.Lib.E.MeasLimit
public import NYMomentum.Lib.I.FreeLimit

/-!
# Short time averages

If the occupation numbers of a state are the indicator of a finite set `S` of modes, then its
averaged momentum measure over a sufficiently short time interval is close to the lattice measure
of `S`. The proof uses only the continuity of the evolution and the conservation of the mass.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- The sum of the occupation numbers does not depend on time. -/
theorem tsum_N_evolve (Γ : DensityMatrix d L) (W : Interaction d R) (t : ℝ) :
    ∑' k, ENNReal.ofReal ((Γ.evolve W t).N k) = ∑' k, ENNReal.ofReal ((Γ.evolve W 0).N k) := by
  have hL : 0 < L := Fact.out
  have h : ∀ s, (Γ.evolve W s).momentumMeasure Set.univ = ENNReal.ofReal ((L ^ d)⁻¹) *
      ∑' k, ENNReal.ofReal ((Γ.evolve W s).N k) := fun s => by
    have h := E.lintegral_momentumMeasure (Γ.evolve W s) (e := fun _ => 1) continuous_const
    simpa only [ENNReal.ofReal_one, lintegral_const, one_mul, mul_one] using h
  have h1 := E.mass_evolve Γ W t 0
  rw [h, h] at h1
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 h1

theorem evolve_zero_N (Γ : DensityMatrix d L) (W : Interaction d R) (k : Mode d) :
    (Γ.evolve W 0).N k = Γ.N k := by
  have h : (Γ.evolve W 0).op = Γ.op := by
    rw [E.evolve_op, neg_zero, A.propagator_zero]
    rfl
  rw [DensityMatrix.N, DensityMatrix.N, h]

/-- For short times the occupations in `S` stay close to `1`, and the total occupation outside `S`
is small. -/
theorem exists_time (W : Interaction d R) {Γ : DensityMatrix d L} {S : Finset (Mode d)}
    (hΓ : ∀ k, Γ.N k = if k ∈ S then 1 else 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ, 0 < τ ∧ τ ≤ L⁻¹ ∧ ∀ t ∈ Set.Icc 0 τ, (∀ k ∈ S, 1 - ε ≤ (Γ.evolve W t).N k) ∧
      ∑' k : Mode d, (if k ∈ S then 0 else ENNReal.ofReal ((Γ.evolve W t).N k)) ≤
        ENNReal.ofReal ε := by
  have hL : 0 < L := Fact.out
  have hc : Continuous fun t => ∑ k ∈ S, (Γ.evolve W t).N k :=
    continuous_finsetSum _ fun k _ => E.continuous_N_evolve Γ W k
  have h0 : ∀ k, (Γ.evolve W 0).N k = if k ∈ S then 1 else 0 := fun k =>
    (evolve_zero_N Γ W k).trans (hΓ k)
  have h1 : ∑ k ∈ S, (Γ.evolve W 0).N k = S.card := by
    rw [Finset.sum_congr rfl fun k hk => (h0 k).trans (ite_eq_left hk)]
    simp
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), (S.card : ℝ) - ε < ∑ k ∈ S, (Γ.evolve W t).N k := by
    refine (hc.tendsto 0).eventually_const_lt ?_
    rw [h1]; linarith
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨min (δ / 2) L⁻¹, lt_min (by linarith) (by positivity), min_le_right _ _, fun t ht => ?_⟩
  have h4 : (S.card : ℝ) - ε < ∑ k ∈ S, (Γ.evolve W t).N k := by
    refine h3 ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_left _ _)]
  constructor
  · intro k hk
    have h5 : ∑ l ∈ S.erase k, (Γ.evolve W t).N l ≤ (S.erase k).card := by
      refine (Finset.sum_le_sum fun l _ => I.N_le_one _ l).trans ?_
      simp
    rw [Finset.card_erase_of_mem hk, Nat.cast_sub (Finset.card_pos.2 ⟨k, hk⟩), Nat.cast_one] at h5
    rw [← Finset.add_sum_erase S _ hk] at h4
    linarith
  · have h6 : ∑' k : Mode d, ENNReal.ofReal ((Γ.evolve W 0).N k) = S.card := by
      rw [tsum_eq_sum (s := S) fun k hk => by rw [h0, ite_eq_right hk, ENNReal.ofReal_zero],
        Finset.sum_congr rfl fun k hk => by rw [h0, ite_eq_left hk, ENNReal.ofReal_one]]
      simp
    have h7 : ∑' k : Mode d, (if k ∈ S then ENNReal.ofReal ((Γ.evolve W t).N k) else 0) =
        ENNReal.ofReal (∑ k ∈ S, (Γ.evolve W t).N k) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => I.N_nonneg _ k,
        tsum_eq_sum (s := S) fun k hk => ite_eq_right hk]
      exact Finset.sum_congr rfl fun k hk => ite_eq_left hk
    have h8 := tsum_N_evolve Γ W t
    rw [h6] at h8
    have h9 : ∑' k : Mode d, ENNReal.ofReal ((Γ.evolve W t).N k) =
        ENNReal.ofReal (∑ k ∈ S, (Γ.evolve W t).N k) +
        ∑' k : Mode d, (if k ∈ S then 0 else ENNReal.ofReal ((Γ.evolve W t).N k)) := by
      rw [← h7, ← tsum_add]
      refine tsum_congr fun k => ?_
      split_ifs <;> simp
    rw [h9] at h8
    refine (ENNReal.add_le_add_iff_left
      (ENNReal.ofReal_ne_top (r := ∑ k ∈ S, (Γ.evolve W t).N k))).1 ?_
    rw [h8, ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => I.N_nonneg _ k) hε.le,
      ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- An integral against the averaged measure. -/
theorem lintegral_averagedMeasure (W : Interaction d R) (Γ : DensityMatrix d L) (τ : ℝ)
    (F : Space d → ℝ≥0∞) :
    ∫⁻ p, F p ∂Γ.averagedMeasure W 0 τ = ENNReal.ofReal ((L ^ d)⁻¹) * ∑' k : Mode d,
      (∫⁻ t, ENNReal.ofReal ((Γ.evolve W t).N k)
        ∂(ENNReal.ofReal τ⁻¹ • volume.restrict (Set.Icc 0 τ))) * F (momentum L k) := by
  rw [DensityMatrix.averagedMeasure, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul,
    zero_add, mul_inv, mul_comm τ⁻¹, ENNReal.ofReal_mul (by have : 0 < L := Fact.out; positivity),
    mul_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun k => ?_
  rw [lintegral_smul_measure, lintegral_dirac, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
    mul_assoc]

/-- **The averaged measure over a short time** is close to the lattice measure of `S`. -/
theorem exists_short_average (W : Interaction d R) {Γ : DensityMatrix d L} {S : Finset (Mode d)}
    (hΓ : ∀ k, Γ.N k = if k ∈ S then 1 else 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ, 0 < τ ∧ τ ≤ L⁻¹ ∧ ∀ F : Space d → ℝ≥0∞,
      ENNReal.ofReal (1 - ε) * (ENNReal.ofReal ((L ^ d)⁻¹) * ∑ k ∈ S, F (momentum L k)) ≤
        ∫⁻ p, F p ∂Γ.averagedMeasure W 0 τ ∧
      ∀ M : ℝ≥0∞, (∀ p, p ∉ (momentum L '' (S : Set (Mode d))) → F p ≤ M) →
        ∫⁻ p, F p ∂Γ.averagedMeasure W 0 τ ≤ ENNReal.ofReal ((L ^ d)⁻¹) *
          (∑ k ∈ S, F (momentum L k) + ENNReal.ofReal ε * M) := by
  classical
  obtain ⟨τ, hτ, hτL, h⟩ := exists_time W hΓ hε
  refine ⟨τ, hτ, hτL, fun F => ?_⟩
  set κ : Measure ℝ := ENNReal.ofReal τ⁻¹ • volume.restrict (Set.Icc 0 τ) with hκ
  have hκ1 : IsProbabilityMeasure κ := ⟨by
    rw [hκ, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hτ.ne', ENNReal.ofReal_one]⟩
  have hae : ∀ᵐ t ∂κ, t ∈ Set.Icc 0 τ :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have hm : ∀ k, Measurable fun t => ENNReal.ofReal ((Γ.evolve W t).N k) := fun k =>
    (E.continuous_N_evolve Γ W k).measurable.ennreal_ofReal
  rw [lintegral_averagedMeasure W Γ τ F]
  constructor
  · rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_) (sum_le_tsum S)
    refine mul_le_mul_left ?_ _
    calc ENNReal.ofReal (1 - ε) = ∫⁻ _, ENNReal.ofReal (1 - ε) ∂κ := by simp
      _ ≤ _ := lintegral_mono_ae (hae.mono fun t ht => ENNReal.ofReal_le_ofReal ((h t ht).1 k hk))
  · intro M hM
    refine mul_le_mul_right ?_ _
    have hinj : ∀ k ∉ S, F (momentum L k) ≤ M := by
      intro k hk
      refine hM _ ?_
      rintro ⟨l, hl, hlk⟩
      refine hk ?_
      have : l = k := by
        funext i
        have h1 := congrArg (fun p : Space d => p.ofLp i) hlk
        simp only [momentum] at h1
        have hL : 0 < L := Fact.out
        have h2 : (2 * Real.pi / L) ≠ 0 := by positivity
        exact_mod_cast mul_left_cancel₀ h2 h1
      exact this ▸ hl
    calc ∑' k, (∫⁻ t, ENNReal.ofReal ((Γ.evolve W t).N k) ∂κ) * F (momentum L k)
        ≤ ∑' k, ((if k ∈ S then F (momentum L k) else 0) +
            (∫⁻ t, (if k ∈ S then 0 else ENNReal.ofReal ((Γ.evolve W t).N k)) ∂κ) * M) := by
          refine tsum_le_tsum fun k => ?_
          by_cases hk : k ∈ S
          · simp only [ite_eq_left hk, lintegral_zero, zero_mul, add_zero]
            refine (mul_le_mul_left (?_ : _ ≤ (1 : ℝ≥0∞)) _).trans_eq (one_mul _)
            calc ∫⁻ t, ENNReal.ofReal ((Γ.evolve W t).N k) ∂κ ≤ ∫⁻ _, 1 ∂κ :=
                  lintegral_mono fun t => ENNReal.ofReal_le_one.2 (I.N_le_one _ k)
              _ = 1 := by simp
          · simp only [ite_eq_right hk, zero_add]
            exact mul_le_mul_right (hinj k hk) _
      _ = ∑ k ∈ S, F (momentum L k) + (∫⁻ t, ∑' k : Mode d,
            (if k ∈ S then 0 else ENNReal.ofReal ((Γ.evolve W t).N k)) ∂κ) * M := by
          rw [tsum_add, ENNReal.tsum_mul_right, lintegral_tsum fun k => ?_]
          · congr 1
            rw [tsum_eq_sum (s := S) fun k hk => ite_eq_right hk]
            exact Finset.sum_congr rfl fun k hk => ite_eq_left hk
          · split_ifs
            · exact aemeasurable_const
            · exact (hm k).aemeasurable
      _ ≤ _ := by
          gcongr
          calc _ ≤ ∫⁻ _, ENNReal.ofReal ε ∂κ := lintegral_mono_ae (hae.mono fun t ht => (h t ht).2)
            _ = _ := by simp

end NYMomentum.M

end
