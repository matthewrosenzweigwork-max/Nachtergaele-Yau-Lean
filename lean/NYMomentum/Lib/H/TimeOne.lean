module

public import NYMomentum.Lib.H.TwoTimes
public import NYMomentum.Lib.H.SectorBound
public import NYMomentum.Defs.DensityMatrixM

/-!
# Times with a finite exponential moment

(tex 1264-1282) From the two-time property: `{t : M_a(t) ≤ K}` is locally finite, and the times
with some finite exponential moment are countable.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The times at which `‖Q_M ψ_t‖² ≤ C e^{-aM}` for every `M` are locally finite. -/
theorem finite_times_of_two {W : Interaction d R} {ψ : sector d L n} (h : TwoTimes W ψ)
    {a : ℝ} (ha : 0 < a) (C s t : ℝ) :
    ({τ | ∀ M : ℝ, highMass (sectorPropagator W n τ ψ : L2 d L n) M ≤
      ENNReal.ofReal (C * Real.exp (-(a * M)))} ∩ Set.Icc s t).Finite := by
  set S := {τ | ∀ M : ℝ, highMass (sectorPropagator W n τ ψ : L2 d L n) M ≤
      ENNReal.ofReal (C * Real.exp (-(a * M)))} with hS
  have hSc : IsClosed S := by
    have e : S = ⋂ M : ℝ, {τ | highMass (sectorPropagator W n τ ψ : L2 d L n) M ≤
      ENNReal.ofReal (C * Real.exp (-(a * M)))} := by ext; simp [hS]
    rw [e]
    exact isClosed_iInter fun M => isClosed_le (continuous_highMass_evolve W ψ M) continuous_const
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    Set.inter_subset_right
  rw [accPt_iff_frequently] at hx
  obtain ⟨y, hy, hy2⟩ := exists_seq_forall_of_frequently hx
  have hxS : x ∈ S := hSc.mem_of_tendsto hy (Eventually.of_forall fun i => (hy2 i).2.1)
  have hne (i : ℕ) : y i - x ≠ 0 := sub_ne_zero.2 (hy2 i).1
  have hh : Tendsto (fun i => y i - x) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hy.sub_const x, Eventually.of_forall hne⟩
  set c := a / 4 with hc
  have hc0 : 0 < c := by positivity
  set M : ℕ → ℝ := fun i => -(3 / c) * Real.log (y i - x) with hM
  have hMt : Tendsto M atTop atTop :=
    (Real.tendsto_log_nhdsNE_zero.comp hh).const_mul_atBot_of_neg
      (neg_lt_zero.2 (by positivity))
  have hexp (i : ℕ) : |y i - x| = Real.exp (-(c * M i / 3)) := by
    rw [← Real.exp_log_eq_abs (hne i)]
    congr 1
    simp only [hM]
    field_simp
  refine h.not_eventually (t := x) hc0 (by norm_num : (0 : ℝ) < 1 / 4) le_rfl M
    (fun i => y i - x) hMt ?_
  have h1 : Tendsto (fun i => 2 * c * M i) atTop atTop := hMt.const_mul_atTop (by positivity)
  filter_upwards [hMt.eventually_ge_atTop 0, h1.eventually_ge_atTop C] with i hi hC
  have hcM : 0 ≤ c * M i := mul_nonneg hc0.le hi
  have hb : C * Real.exp (-(a * M i)) ≤ Real.exp (-c * M i) ^ 2 := by
    have h2 : C ≤ Real.exp (2 * c * M i) := by linarith [Real.add_one_le_exp (2 * c * M i)]
    calc C * Real.exp (-(a * M i)) ≤ Real.exp (2 * c * M i) * Real.exp (-(a * M i)) := by gcongr
      _ = Real.exp (-c * M i) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul, hc]; congr 1; push_cast; ring
  refine ⟨?_, ?_, (hxS _).trans (ENNReal.ofReal_le_ofReal hb), ?_⟩
  · rw [hexp]; exact Real.exp_le_exp.2 (by linarith)
  · rw [hexp]; exact Real.exp_le_exp.2 (by linarith)
  · rw [add_sub_cancel]
    exact ((hy2 i).2.1 _).trans (ENNReal.ofReal_le_ofReal hb)

/-- A bound on the exponential moment gives an exponential bound of the mass outside the cutoff. -/
theorem highMass_le_of_M_le {Γ : DensityMatrix d L} {W : Interaction d R} {ψ : sector d L n}
    {lam : ℝ} (hl : 0 < lam) {t : ℝ} (hb : ∀ M : ℝ,
      ENNReal.ofReal lam * highMass (sectorPropagator W n t ψ : L2 d L n) M ≤
        (Γ.evolve W t).tail M) {a K : ℝ} (ha : 0 < a)
    (hK : (Γ.evolve W t).M a ≤ ENNReal.ofReal K) (M : ℝ) :
    highMass (sectorPropagator W n t ψ : L2 d L n) M ≤
      ENNReal.ofReal (K / lam * Real.exp (-(a * M))) := by
  have h1 := ((hb M).trans (tail_le_M _ ha.le M)).trans (mul_le_mul_right hK _)
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hl))
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_div_of_pos hl] at h1
  refine h1.trans (le_of_eq (congrArg _ ?_))
  ring

/-- `th:time(i)` from the two-time property. -/
theorem time_i_of_two (W : Interaction d R) (Γ : DensityMatrix d L)
    (h2 : 0 < Γ.prob {n | 2 ≤ n})
    (two : ∀ n, 2 ≤ n → ∀ ψ : sector d L n, ‖ψ‖ = 1 → TwoTimes W ψ) :
    (∀ a K : ℝ, 0 < a → 0 < K → ∀ s t : ℝ,
      ({τ | (Γ.evolve W τ).M a ≤ ENNReal.ofReal K} ∩ Set.Icc s t).Finite) ∧
    {τ | ∃ a > 0, (Γ.evolve W τ).M a < ∞}.Countable := by
  obtain ⟨n, hn, ψ, hψ, lam, hl, hb⟩ := exists_sector_bound (R := R) Γ h2
  have h1 : ∀ a K : ℝ, 0 < a → 0 < K → ∀ s t : ℝ,
      ({τ | (Γ.evolve W τ).M a ≤ ENNReal.ofReal K} ∩ Set.Icc s t).Finite := by
    intro a K ha _ s t
    refine (finite_times_of_two (two n hn ψ hψ) ha (K / lam) s t).subset ?_
    exact Set.inter_subset_inter_left _ fun τ hτ M => highMass_le_of_M_le hl (hb W τ) ha hτ M
  refine ⟨h1, ?_⟩
  have h3 : (⋃ p : ℕ × ℕ × ℕ, {τ | (Γ.evolve W τ).M (1 / (p.1 + 1)) ≤
      ENNReal.ofReal (p.2.1 + 1)} ∩ Set.Icc (-(p.2.2 : ℝ)) p.2.2).Countable :=
    Set.countable_iUnion fun p => (h1 _ _ (by positivity) (by positivity) _ _).countable
  refine h3.mono ?_
  rintro τ ⟨a, ha, hτ⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt ha
  obtain ⟨K, hK⟩ := exists_nat_ge ((Γ.evolve W τ).M a).toReal
  obtain ⟨m, hm⟩ := exists_nat_ge |τ|
  refine Set.mem_iUnion.2 ⟨(j, K, m), ?_, abs_le.1 hm⟩
  have h4 : (Γ.evolve W τ).M (1 / (j + 1)) ≤ (Γ.evolve W τ).M a := by
    rw [DensityMatrix.M, DensityMatrix.M]
    refine mul_le_mul_right (_root_.tsum_le_tsum fun k => ?_) _
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
  refine h4.trans ?_
  rw [← ENNReal.ofReal_toReal hτ.ne]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end NYMomentum.H

end
