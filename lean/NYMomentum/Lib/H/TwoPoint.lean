module

public import NYMomentum.Lib.H.TwoTimes
public import NYMomentum.Lib.H.Rectangle
public import NYMomentum.Lib.H.FourProduct
public import NYMomentum.Lib.H.Spread
public import NYMomentum.Frozen.CorUnique

/-!
# `lem:two` (tex 1130-1290)

The momentum tail of a wave function cannot be exponentially small at two times whose distance is
between `e^{-cM/2}` and `e^{-ηcM}`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The product of the four corner values vanishes almost everywhere only for `ψ = 0`. -/
theorem eq_zero_of_four (hn : 2 ≤ n) (ψ : L2 d L n)
    (h : (four fun i j (y : EuclideanSpace ℝ (Fin ((n + 2) * d))) =>
      ψ (cov d L (n + 2) y ∘ G.corner hn i j)) =ᵐ[volume] 0) : ψ = 0 := by
  set Z : Set (Config d L n) := {X | ψ X ≠ 0} with hZdef
  have hZ : MeasurableSet Z :=
    ((Lp.stronglyMeasurable ψ).measurable (measurableSet_singleton 0)).compl
  have hc (i j : Bool) : Measurable fun Y : Config d L (n + 2) => Y ∘ G.corner hn i j :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hZ' : MeasurableSet {Y : Config d L (n + 2) | ∀ i j, Y ∘ G.corner hn i j ∈ Z} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => hc i j hZ
  have h1 := ae_config_of_cov hZ' (by
    filter_upwards [h] with y hy hyZ
    have h2 := fun i j => hyZ i j
    simp only [four, Pi.zero_apply, mul_eq_zero] at hy
    rcases hy with (hy | hy) | (hy | hy)
    · exact h2 _ _ hy
    · exact h2 _ _ hy
    · exact h2 _ _ hy
    · exact h2 _ _ hy)
  have h3 := null_of_corners (α := Torus d L) hn hZ h1
  refine Lp.ext ?_
  filter_upwards [h3, Lp.coeFn_zero ℂ 2 (volume : Measure (Config d L n))] with X hX h0
  rw [h0]
  exact not_not.1 hX

/-- The data at the cutoffs `M_i`. -/
theorem false_of_data (W : Interaction d R) (hW : Standing W L) (hn : 2 ≤ n) (ψ : L2 d L n)
    (hψ : ‖ψ‖ = 1) {M σ : ℕ → ℝ} (hM : Tendsto M atTop atTop) (hM0 : ∀ i, 0 ≤ M i)
    (hσ0 : ∀ i, 0 ≤ σ i) (hσ : Tendsto σ atTop (𝓝 0)) (u F : ℕ → L2 d L n) {C c b : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hc : 0 < c) (hb : 0 < b) (hu : ∀ i, csum (M i) (u i) ≤ C * (1 + M i) ^ k)
    (hF : ∀ i, csum (M i) (F i) ≤ C * (1 + M i) ^ k)
    (hFu : ∀ i X, ‖trg (M i) (F i) X - (avgPot W (σ i) X : ℂ) * trg (M i) (u i) X‖ ≤
      C * Real.exp (-c * M i))
    (hlim : ∀ i, eLpNorm (fun X => trg (M i) (u i) X - ψ X) 2 volume ≤
      ENNReal.ofReal (Real.exp (-b * M i))) : False := by
  set N := n + 2 with hN
  -- exponential sums
  choose fz hfz hfz' using fun (i : ℕ) (k j : Bool) =>
    exists_expSum_trg (N := N) (hM0 i) (F i) (G.corner hn k j)
  choose az haz haz' using fun (i : ℕ) (k j : Bool) =>
    exists_expSum_trg (N := N) (hM0 i) (u i) (G.corner hn k j)
  have hS0 (i : ℕ) : 0 ≤ C * (1 + M i) ^ k := (csum_nonneg _ _).trans (hu i)
  have hA (i : ℕ) := expSum_four fun k j => (haz i k j).mono (hu i)
  have hB (i : ℕ) := expSum_rect (fun k j => (hfz i k j).mono (hF i))
    fun k j => (haz i k j).mono (hu i)
  obtain ⟨E, hE0, hE⟩ := exists_pow_le_exp (k * 4) one_pos
  have hS4 (i : ℕ) : (C * (1 + M i) ^ k) ^ 4 ≤ C ^ 4 * E * Real.exp (M i) := by
    have h1 := hE (M i) (hM0 i)
    rw [one_mul] at h1
    calc _ = C ^ 4 * (1 + M i) ^ (k * 4) := by rw [mul_pow, pow_mul]
      _ ≤ C ^ 4 * (E * Real.exp (M i)) := by gcongr
      _ = _ := by ring
  obtain ⟨GG, hGG⟩ := exists_expGrowth (N := N * d) 1 (q₀ := 4 * (n * d)) (by positivity)
    (4 * (C ^ 4 * E)) (by positivity)
  have hQ (i : ℕ) : 4 * (n * d * M i) = 4 * (n * d) * M i := by ring
  have hgA (i : ℕ) : ExpGrowth 1 GG (M i) (four (az i)) := by
    refine hGG _ _ (hM0 i) ?_
    have := hA i
    rw [hQ] at this
    refine this.mono ((hS4 i).trans ?_)
    have h0 : 0 ≤ C ^ 4 * E * Real.exp (M i) := by positivity
    linarith
  have hgB (i : ℕ) : ExpGrowth 1 GG (M i) (rect (fz i) (az i)) := by
    refine hGG _ _ (hM0 i) ?_
    have := hB i
    rw [hQ] at this
    refine this.mono ?_
    linarith [hS4 i]
  -- the interaction
  obtain ⟨x₀, r₀, hr₀, hw0⟩ := exists_ball_wmix (L := L) W hW hn
  obtain ⟨x₁, hw1⟩ := exists_wmix_ne_zero (L := L) W hW hn
  obtain ⟨E', hE'0, hE'⟩ := exists_pow_le_exp (k * 3) (half_pos hc)
  have hBA (i : ℕ) (y : EuclideanSpace ℝ (Fin (N * d))) :
      ‖rect (fz i) (az i) (realPt y) - ((G.mixed fun k j =>
        avgPot W (σ i) (cov d L N y ∘ G.corner hn k j) : ℝ) : ℂ) * four (az i) (realPt y)‖ ≤
      4 * (C * C ^ 3 * E') * Real.exp (-(c / 2) * M i) := by
    refine (norm_rect_sub_le (e := C * Real.exp (-c * M i)) (S := C * (1 + M i) ^ k)
      (fun k j => ?_) fun k j => ?_).trans ?_
    · rw [hfz', haz']; exact hFu i _
    · rw [haz']; exact (norm_trg_le _ _ _).trans (hu i)
    · have h1 := hE' (M i) (hM0 i)
      calc _ = 4 * (C * C ^ 3) * ((1 + M i) ^ (k * 3) * Real.exp (-c * M i)) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ 4 * (C * C ^ 3) * (E' * Real.exp (c / 2 * M i) * Real.exp (-c * M i)) := by gcongr
        _ = _ := by
            rw [mul_assoc E', ← Real.exp_add]
            have : c / 2 * M i + -c * M i = -(c / 2) * M i := by ring
            rw [this]; ring
  obtain ⟨x, r, hr, C', c', hc', hsmall⟩ := exists_ball_small one_pos GG hM0
    (fun i => rect (fz i) (az i)) hgB (fun i => ⟨_, fun y => (hB i).norm_realPt_le y⟩)
    (fun i y => four (az i) (realPt y))
    (β := fun y => (wmix W hn (cov d L N y) : ℂ))
    (Complex.continuous_ofReal.comp ((continuous_wmix W hn).comp continuous_cov))
    (fun i y => ((G.mixed fun k j => avgPot W (σ i) (cov d L N y ∘ G.corner hn k j) : ℝ) : ℂ))
    (fun ρ hρ => eventually_mixed_avgPot W hn hσ0 hσ hρ) (half_pos hc) hBA hr₀
    (fun y hy => by rw [hw0 y hy, Complex.ofReal_zero])
    (Complex.ofReal_ne_zero.2 hw1)
  -- the limit
  set f : EuclideanSpace ℝ (Fin (N * d)) → ℂ :=
    four fun i j y => ψ (cov d L N y ∘ G.corner hn i j) with hf
  have hconv (K : Set (EuclideanSpace ℝ (Fin (N * d)))) (hK : IsCompact K) :
      ExpConv M (volume.restrict K) (1 / 2) (fun i y => four (az i) (realPt y)) f := by
    have h1 := ExpConv.four hM0 fun k j => expConv_pull (G.corner_injective hn k j) hK hb
      (fun i => continuous_trg (M i) (u i)) ψ hlim
    have e : (fun (i : ℕ) (y : EuclideanSpace ℝ (Fin (N * d))) => four (az i) (realPt y)) =
        fun i => four fun k j y => trg (M i) (u i) (cov d L N y ∘ G.corner hn k j) := by
      funext i y
      simp only [four, haz']
    rw [e]
    exact h1
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
  have hball : ∀ᵐ y ∂volume.restrict (Metric.ball x (r / 2)), f y = 0 := by
    have hK := isCompact_closedBall x (r / 2)
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall x (r / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have h1 := (hconv _ hK).ae_eq_zero hM hhalf hc' (by
      filter_upwards [hsmall] with i hi
      filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
      exact hi y (Metric.closedBall_subset_ball (half_lt_self hr) hy))
    exact ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall h1
  have hfm : AEStronglyMeasurable f volume := by
    have h1 : Measurable (ψ : Config d L n → ℂ) := (Lp.stronglyMeasurable ψ).measurable
    have h2 (i j : Bool) : Measurable fun y : EuclideanSpace ℝ (Fin (N * d)) =>
        ψ (cov d L N y ∘ G.corner hn i j) :=
      h1.comp ((measurable_pi_iff.2 fun j => measurable_pi_apply _ :
        Measurable fun Y : Config d L N => Y ∘ G.corner hn i j).comp continuous_cov.measurable)
    exact (((h2 _ _).mul (h2 _ _)).mul ((h2 _ _).mul (h2 _ _))).aestronglyMeasurable
  have hf0 : f =ᵐ[volume] 0 := by
    refine cor_unique one_pos GG M hM (fun i => four (az i)) hgA f hfm (p := 1 / 2)
      (pos_iff_ne_zero.2 hhalf) (by simp) (fun K hK => ?_) (fun K _ => ?_) x (half_pos hr) hball
    · obtain ⟨-, -, -, C₁, c₁, -, hc₁, h1⟩ := hconv K hK
      exact ⟨C₁, c₁, hc₁, h1⟩
    · refine ⟨max (C ^ 4 * (4 * (n * d))) ((k * 4 + 1 : ℕ) : ℝ), fun i y _ => ?_⟩
      have h1 := (hA i).norm_fderiv_le (by have := hM0 i; positivity) y
      have h2 : 1 ≤ 1 + M i := by linarith [hM0 i]
      refine h1.trans ?_
      calc _ = C ^ 4 * (4 * (n * d)) * ((1 + M i) ^ (k * 4) * M i) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ C ^ 4 * (4 * (n * d)) * ((1 + M i) ^ (k * 4) * (1 + M i)) := by
            gcongr; linarith
        _ = C ^ 4 * (4 * (n * d)) * (1 + M i) ^ ((k * 4 + 1 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast, pow_succ (1 + M i)]
        _ ≤ _ := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
  have h0 := eq_zero_of_four hn ψ hf0
  rw [h0, norm_zero] at hψ
  exact zero_ne_one hψ

/-- `lem:two`. -/
theorem two_times (W : Interaction d R) (hW : Standing W L) (hn : 2 ≤ n) (ψ : sector d L n)
    (hψ : ‖ψ‖ = 1) : TwoTimes W ψ := by
  rintro t c η hc hη hη' ⟨M, h, hM, hall⟩
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hM.eventually_ge_atTop 0)
  obtain ⟨C, a, c', k, hC, ha, hc', huni⟩ := exists_uniform W L n hc hη hη'
  have hM' : Tendsto (fun i => M (i + i₀)) atTop atTop := hM.comp (tendsto_add_atTop_nat i₀)
  have hM0 (i : ℕ) : 0 ≤ M (i + i₀) := hi₀ _ (Nat.le_add_left _ _)
  have hcut (i : ℕ) (s : ℝ) (hs : s ∈ ({t, t + h i} : Set ℝ)) :
      ‖sectorPropagator W n s ψ - cut (M i) (sectorPropagator W n s ψ)‖ ≤ Real.exp (-c * M i) :=
    norm_sub_cut_le (Real.exp_pos _).le ((hall i).2.2 s hs)
  choose F hF hFu using fun i => huni ψ hψ t (h (i + i₀)) (M (i + i₀)) (hM0 i)
    (hall (i + i₀)).1 (hall (i + i₀)).2.1 (hcut _ _ (Or.inl rfl)) (hcut _ _ (Or.inr rfl))
  have hψt : ‖sectorPropagator W n t ψ‖ = 1 := by rw [norm_sectorPropagator, hψ]
  set q := pwc d L n * (L + 1) ^ (n * d) with hq
  have hq0 : 0 ≤ q := by
    have hL : 0 < L := Fact.out
    exact mul_nonneg pwc_pos.le (by positivity)
  refine false_of_data W hW hn (sectorPropagator W n t ψ : L2 d L n) hψt hM' hM0
    (σ := fun i => Real.exp (-a * M (i + i₀))) (fun i => (Real.exp_pos _).le) ?_
    (fun i => (cut (M (i + i₀)) (sectorPropagator W n t ψ) : L2 d L n)) F (C := C + q) (c := c')
    (b := c) (k := k + n * d) (by positivity) hc' hc (fun i => ?_) (fun i => ?_) (fun i X => ?_)
    fun i => ?_
  · have h1 : Tendsto (fun i => -a * M (i + i₀)) atTop atBot :=
      hM'.const_mul_atTop_of_neg (neg_lt_zero.2 ha)
    exact Real.tendsto_exp_atBot.comp h1
  · have h1 : ‖(cut (M (i + i₀)) (sectorPropagator W n t ψ) : L2 d L n)‖ ≤ 1 :=
      (norm_cut_le (sectorPropagator W n t ψ) _).trans hψt.le
    refine (csum_le_of_norm_le (hM0 i) h1).trans ?_
    have h2 : 1 ≤ 1 + M (i + i₀) := by linarith [hM0 i]
    rw [mul_one, ← hq]
    exact mul_le_mul (by linarith) (pow_le_pow_right₀ h2 (by omega)) (by positivity) (by positivity)
  · have h2 : 1 ≤ 1 + M (i + i₀) := by linarith [hM0 i]
    refine (hF i).trans ?_
    exact mul_le_mul (by linarith) (pow_le_pow_right₀ h2 (by omega)) (by positivity) (by positivity)
  · exact (hFu i X).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · have h1 := hcut (i + i₀) t (Or.inl rfl)
    set D := sectorPropagator W n t ψ
    have h2 : (fun X => trg (M (i + i₀)) (cut (M (i + i₀)) D : L2 d L n) X -
        (D : L2 d L n) X) =ᵐ[volume] ((cut (M (i + i₀)) D : L2 d L n) - (D : L2 d L n) : L2 d L n) := by
      filter_upwards [ae_eq_trg (u := (cut (M (i + i₀)) D : L2 d L n))
        (fun K hK => coeff_cut_of_notMem _ hK),
        Lp.coeFn_sub (cut (M (i + i₀)) D : L2 d L n) (D : L2 d L n)] with X h3 h4
      rw [h4, Pi.sub_apply, h3]
    rw [eLpNorm_congr_ae h2, ← ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Lp.norm_def, norm_sub_rev]
    exact h1

end NYMomentum.H

end
