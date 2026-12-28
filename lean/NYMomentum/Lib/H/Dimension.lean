module

public import NYMomentum.Lib.H.TwoTimes
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The covering argument

(tex 1284-1312) From the two-time property: for every `c > 0`, the times `t` such that
`‖Q_m ψ_t‖ ≤ e^{-cm}` for infinitely many integers `m` form a set of Hausdorff dimension zero.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- A limsup set covered at stage `m` by `(A+1) e^{ηcm}` sets of diameter `e^{-cm/2}` is null. -/
theorem hausdorffMeasure_limsup_eq_zero {c η s : ℝ} (hc : 0 < c) (hη : 0 < η) (hs : 0 < s)
    (hηs : η < s / 2) (k : ℕ) (S : ℕ → Set ℝ)
    (hS : ∀ m : ℕ, ∀ t ∈ S m, ∀ t' ∈ S m, |t' - t| ≤ Real.exp (-η * c * m) →
      |t' - t| ≤ Real.exp (-c * m / 2)) :
    Measure.hausdorffMeasure s
      {t : ℝ | t ∈ Set.Icc (-(k : ℝ)) k ∧ ∃ᶠ m : ℕ in atTop, t ∈ S m} = 0 := by
  classical
  set ℓ : ℕ → ℝ := fun m => Real.exp (-η * c * m) with hℓ
  have hℓ0 (m) : 0 < ℓ m := Real.exp_pos _
  set N : ℕ → ℕ := fun m => ⌊2 * k / ℓ m⌋₊ + 1 with hN
  set P : ℕ → ℕ × ℕ → Set ℝ := fun n p => if p.2 < N (p.1 + n) then
    S (p.1 + n) ∩ Set.Ico (-(k : ℝ) + p.2 * ℓ (p.1 + n)) (-(k : ℝ) + (p.2 + 1) * ℓ (p.1 + n))
    else ∅ with hP
  have hdiam (n : ℕ) (p : ℕ × ℕ) :
      Metric.ediam (P n p) ≤ ENNReal.ofReal (Real.exp (-c * (p.1 + n : ℕ) / 2)) := by
    refine Metric.ediam_le fun x hx y hy => ?_
    simp only [hP] at hx hy
    split_ifs at hx hy with h
    · rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal (hS _ y hy.1 x hx.1 ?_)
      obtain ⟨-, h1, h2⟩ := hx
      obtain ⟨-, h3, h4⟩ := hy
      change |x - y| ≤ ℓ (p.1 + n)
      rw [abs_le]
      constructor <;> linarith
    · exact absurd hx (Set.notMem_empty _)
  set g : ℕ → ℝ≥0∞ := fun m =>
    ENNReal.ofReal ((2 * k + 1) * Real.exp (-((s / 2 - η) * c)) ^ m) with hg
  have hq : 0 < (s / 2 - η) * c := mul_pos (by linarith) hc
  have hgs : ∑' m, g m ≠ ∞ := by
    have h1 : Summable fun m : ℕ => (2 * (k : ℝ) + 1) * Real.exp (-((s / 2 - η) * c)) ^ m :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
    rw [hg, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h1]
    exact ENNReal.ofReal_ne_top
  have hNg (m : ℕ) : (N m : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-c * m / 2)) ^ s ≤ g m := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N m : ℝ) ≤ (2 * k + 1) * Real.exp (η * c * m) := by
      have h2 : 2 * (k : ℝ) / ℓ m = 2 * k * Real.exp (η * c * m) := by
        rw [hℓ, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
      have h3 : (⌊2 * (k : ℝ) / ℓ m⌋₊ : ℝ) ≤ 2 * k / ℓ m :=
        Nat.floor_le (div_nonneg (by positivity) (hℓ0 m).le)
      have h4 : 1 ≤ Real.exp (η * c * m) := Real.one_le_exp (by positivity)
      simp only [hN]; push_cast
      rw [h2] at h3 ⊢
      linarith
    calc (N m : ℝ) * Real.exp (-c * m / 2 * s) ≤
        (2 * k + 1) * Real.exp (η * c * m) * Real.exp (-c * m / 2 * s) := by gcongr
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_natCast_mul]; congr 2; ring
  have hcov := Measure.hausdorffMeasure_le_liminf_tsum (X := ℝ) s
    {t | t ∈ Set.Icc (-(k : ℝ)) k ∧ ∃ᶠ m : ℕ in atTop, t ∈ S m} (l := atTop)
    (fun n : ℕ => ENNReal.ofReal (Real.exp (-c * n / 2))) ?_ P ?_ ?_
  · refine le_antisymm (hcov.trans ?_) zero_le
    have h5 := ENNReal.tendsto_sum_nat_add g hgs
    rw [← h5.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    rw [_root_.tsum_prod']
    refine _root_.tsum_le_tsum fun l => ?_
    refine le_trans ?_ (hNg (l + n))
    rw [tsum_eq_sum (s := Finset.range (N (l + n))) fun i hi => by
      simp only [hP, Finset.mem_range] at hi ⊢
      simp [hi, hs]]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal
      (Real.exp (-c * (l + n : ℕ) / 2)) ^ s) fun i _ => ?_).trans (by simp)
    exact ENNReal.rpow_le_rpow (hdiam n (l, i)) hs.le
  · have h1 : Tendsto (fun n : ℕ => Real.exp (-c * n / 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
        (show -(c / 2) < 0 by linarith)
      exact h2.congr fun n => by ring
    simpa using ENNReal.tendsto_ofReal h1
  · refine Eventually.of_forall fun n p => (hdiam n p).trans (ENNReal.ofReal_le_ofReal ?_)
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)]
  · refine Eventually.of_forall fun n t ht => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht
    obtain ⟨m, hm, htm⟩ := frequently_atTop.1 h3 n
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h4 : 0 ≤ (t + k) / ℓ (l + n) := div_nonneg (by linarith) (hℓ0 _).le
    have h5 := Nat.floor_le h4
    have h6 := Nat.lt_floor_add_one ((t + k) / ℓ (l + n))
    rw [le_div_iff₀ (hℓ0 _)] at h5
    rw [div_lt_iff₀ (hℓ0 _)] at h6
    refine Set.mem_iUnion.2 ⟨(l, ⌊(t + k) / ℓ (l + n)⌋₊), ?_⟩
    have h7 : ⌊(t + k) / ℓ (l + n)⌋₊ < N (l + n) := by
      refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
      exact div_le_div_of_nonneg_right (by linarith) (hℓ0 _).le
    simp only [hP, h7, ↓reduceIte]
    exact ⟨htm, by linarith, by linarith⟩

/-- For fixed `c > 0`, small mass outside infinitely many integer cutoffs is exceptional. -/
theorem dimH_limsup_of_two {W : Interaction d R} {ψ : sector d L n} (h : TwoTimes W ψ)
    {c : ℝ} (hc : 0 < c) (k : ℕ) :
    dimH {t : ℝ | t ∈ Set.Icc (-(k : ℝ)) k ∧ ∃ᶠ m : ℕ in atTop,
      highMass (sectorPropagator W n t ψ : L2 d L n) m ≤
        ENNReal.ofReal (Real.exp (-c * m) ^ 2)} = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun s hs => ?_) zero_le
  rw [zero_add]
  obtain ⟨s', hs0, hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
  refine le_trans ?_ hs'.le
  have hs0' : 0 < (s' : ℝ) := by exact_mod_cast hs0
  refine dimH_le_of_hausdorffMeasure_ne_top (d := s') ?_
  set η : ℝ := min (s' / 4) (1 / 4) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  set E : ℕ → Set ℝ := fun m => {t | highMass (sectorPropagator W n t ψ : L2 d L n) m ≤
        ENNReal.ofReal (Real.exp (-c * m) ^ 2)} with hE
  have h0 := hausdorffMeasure_limsup_eq_zero (s := s') hc hη0 hs0'
    ((min_le_left _ _).trans_lt (by linarith)) k
    (fun m => {t | t ∈ E m ∧ ∀ t' ∈ E m, |t' - t| ≤ Real.exp (-η * c * m) →
      |t' - t| < Real.exp (-c * m / 2)})
    (fun m t ht t' ht' hle => (ht.2 t' ht'.1 hle).le)
  refine ne_of_eq_of_ne (measure_mono_null ?_ h0) ENNReal.zero_ne_top
  rintro t ⟨ht, hf⟩
  refine ⟨ht, ?_⟩
  by_contra hnf
  rw [not_frequently] at hnf
  have h1 := hf.and_eventually hnf
  obtain ⟨φ, hφ, hφ2⟩ := extraction_of_frequently_atTop h1
  have h2 (i : ℕ) : ∃ t' ∈ E (φ i), |t' - t| ≤ Real.exp (-η * c * φ i) ∧
      Real.exp (-c * φ i / 2) ≤ |t' - t| := by
    obtain ⟨h3, h4⟩ := hφ2 i
    by_contra! h5
    exact h4 ⟨h3, h5⟩
  choose t' h3 h4 h5 using h2
  refine h.not_eventually (t := t) hc hη0 (min_le_right _ _) (fun i => (φ i : ℝ)) (fun i => t' i - t)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop)
    (Eventually.of_forall fun i => ⟨h5 i, h4 i, (hφ2 i).1, ?_⟩)
  rw [add_sub_cancel]
  exact h3 i

end NYMomentum.H

end
