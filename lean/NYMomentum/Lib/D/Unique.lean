module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.MeanValue
public import NYMomentum.Lib.D.Spread

/-!
# A uniqueness property

Limits, with exponential rate, of holomorphic families of exponential growth cannot vanish on a
ball without vanishing everywhere (the Lib form of `cor:unique`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

public section

namespace NYMomentum.D

variable {D : ℕ}

/-- Continuation by radii: a property of balls that passes to unions and always extends
strictly holds at every radius. -/
theorem forall_radius_of_step {Q : ℝ → Prop} {r : ℝ} (hr : 0 < r) (h0 : Q r)
    (hmono : ∀ ρ σ, ρ ≤ σ → Q σ → Q ρ) (hunion : ∀ R, (∀ ρ < R, Q ρ) → Q R)
    (hstep : ∀ R, 0 < R → Q R → ∃ R' > R, Q R') : ∀ ρ, Q ρ := by
  intro ρ₀
  by_contra hneg
  have hbdd : BddAbove {ρ | Q ρ} :=
    ⟨ρ₀, fun σ hσ => le_of_not_ge fun h => hneg (hmono ρ₀ σ h hσ)⟩
  have hR : Q (sSup {ρ | Q ρ}) := by
    refine hunion _ fun ρ hρ => ?_
    obtain ⟨σ, hσ, hρσ⟩ := exists_lt_of_lt_csSup (s := {ρ | Q ρ}) ⟨r, h0⟩ hρ
    exact hmono ρ σ hρσ.le hσ
  have hR0 : 0 < sSup {ρ | Q ρ} := hr.trans_le (le_csSup hbdd h0)
  obtain ⟨R', hR', hQ'⟩ := hstep _ hR0 hR
  exact absurd (le_csSup hbdd hQ') (not_le.2 hR')

/-- Smallness with a rate independent of the radius on all smaller balls spreads past the
radius. -/
theorem spread_past {τ : ℝ} (hτ : 0 < τ) (G : Set (EuclideanSpace ℂ (Fin D)) → ℝ) (M : ℕ → ℝ)
    (B : ℕ → EuclideanSpace ℂ (Fin D) → ℂ) (hB : ∀ i, ExpGrowth τ G (M i) (B i))
    (x : EuclideanSpace ℝ (Fin D)) {R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hsmall : ∀ r, R / 2 ≤ r → r < R → ∃ C : ℝ, ∀ i, 0 ≤ M i → ∀ y ∈ ball x r,
      ‖B i (realPt y)‖ ≤ C * Real.exp (-c * M i)) :
    ∃ R' > R, ∃ C' : ℝ, ∀ i, 0 ≤ M i → ∀ y ∈ ball x R',
      ‖B i (realPt y)‖ ≤ C' * Real.exp (-(c / 2) * M i) := by
  obtain ⟨δ, hδ, hsp⟩ := spread x (r₁ := R) hc hτ (half_pos hR) G
  set r : ℝ := max (R / 2) (R - δ / 2) with hrdef
  have hrR : r < R := max_lt (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := hsmall r (le_max_left _ _) hrR
  obtain ⟨C', -, hC'⟩ := hsp {i // 0 ≤ M i} (fun i => M i.1) (fun i => B i.1) (fun i => i.2)
    (fun i => hB i.1) r ⟨le_max_left _ _, hrR.le⟩ C (fun i y hy => hC i.1 i.2 y hy)
  refine ⟨r + δ, ?_, C', fun i hi y hy => hC' ⟨i, hi⟩ y hy⟩
  have : R - δ / 2 ≤ r := le_max_right _ _
  linarith

/-- A constant times a decaying exponential of a divergent sequence tends to zero. -/
theorem tendsto_mul_exp_neg {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) (C : ℝ) {c : ℝ}
    (hc : 0 < c) : Tendsto (fun i => C * Real.exp (-c * M i)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i => -c * M i) atTop atBot :=
    hM.const_mul_atTop_of_neg (neg_lt_zero.2 hc)
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C

/-- **Uniqueness, locally uniform case.** -/
theorem unique_sup {τ : ℝ} (hτ : 0 < τ) (G : Set (EuclideanSpace ℂ (Fin D)) → ℝ)
    (M : ℕ → ℝ) (hM : Tendsto M atTop atTop) (B : ℕ → EuclideanSpace ℂ (Fin D) → ℂ)
    (hB : ∀ i, ExpGrowth τ G (M i) (B i)) (f : EuclideanSpace ℝ (Fin D) → ℂ)
    (hsup : ∀ K, IsCompact K → ∃ C c : ℝ, 0 < c ∧ ∀ i, ∀ y ∈ K,
      ‖B i (realPt y) - f y‖ ≤ C * Real.exp (-c * M i))
    (x : EuclideanSpace ℝ (Fin D)) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ y ∈ ball x r, f y = 0) : f = 0 := by
  have htend : ∀ y, Tendsto (fun i => B i (realPt y)) atTop (𝓝 (f y)) := by
    intro y
    obtain ⟨C, c, hc, h⟩ := hsup {y} isCompact_singleton
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => h i y rfl)
      (tendsto_mul_exp_neg hM C hc)
  have hall : ∀ ρ, ∀ y ∈ ball x ρ, f y = 0 := by
    refine forall_radius_of_step (Q := fun ρ => ∀ y ∈ ball x ρ, f y = 0) hr h0
      (fun ρ σ h hσ y hy => hσ y (ball_subset_ball h hy)) (fun R h y hy => ?_)
      (fun R hR hQ => ?_)
    · rw [mem_ball] at hy
      exact h ((dist y x + R) / 2) (by linarith) y (mem_ball.2 (by linarith))
    obtain ⟨C, c, hc, h⟩ := hsup (closedBall x R) (isCompact_closedBall _ _)
    obtain ⟨R', hR', C', hC'⟩ := spread_past hτ G M B hB x hR hc fun ρ _ hρ => by
      refine ⟨C, fun i _ y hy => ?_⟩
      have hyR : y ∈ ball x R := ball_subset_ball hρ.le hy
      have h1 := h i y (ball_subset_closedBall hyR)
      rwa [hQ y hyR, sub_zero] at h1
    refine ⟨R', hR', fun y hy => ?_⟩
    have h1 : Tendsto (fun i => B i (realPt y)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_mul_exp_neg hM C' (half_pos hc))
      filter_upwards [hM.eventually_ge_atTop 0] with i hi
      exact hC' i hi y hy
    exact tendsto_nhds_unique (htend y) h1
  funext y
  exact hall (dist y x + 1) y (mem_ball.2 (by linarith))

/-- Polynomial growth is dominated by any exponential. -/
theorem exists_one_add_rpow_le_exp {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    ∃ A > 0, ∀ m : ℝ, 0 ≤ m → 1 + a * (1 + m) ^ a ≤ A * Real.exp (c * m) := by
  obtain ⟨A, hA0, hA⟩ : ∃ A > 0, ∀ m : ℝ, 0 ≤ m → (1 + m) ^ a ≤ A * Real.exp (c * m) := by
    rcases ha.eq_or_lt with h | h
    · refine ⟨1, one_pos, fun m hm => ?_⟩
      rw [← h, Real.rpow_zero, one_mul]
      exact Real.one_le_exp (mul_nonneg hc.le hm)
    refine ⟨Real.exp (c - a * Real.log (c / a) - a), Real.exp_pos _, fun m hm => ?_⟩
    have h1m : 0 < 1 + m := by linarith
    have hca : 0 < c / a := div_pos hc h
    rw [← Real.exp_add, Real.rpow_def_of_pos h1m]
    refine Real.exp_le_exp.2 ?_
    have h2 := Real.log_le_sub_one_of_pos (mul_pos hca h1m)
    rw [Real.log_mul hca.ne' h1m.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 h.le
    have h4 : a * (c / a * (1 + m)) = c * (1 + m) := by field_simp
    nlinarith
  refine ⟨1 + a * A, by positivity, fun m hm => ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp (c * m) := Real.one_le_exp (mul_nonneg hc.le hm)
  have h2 := mul_le_mul_of_nonneg_left (hA m hm) ha
  linarith

/-- The pointwise bound obtained from an `L^p` bound and a gradient bound: with `q = D/p`,
`m ρ^q ≤ E` at `ρ = min a (m/(1+G))/2` bounds `m`. -/
theorem le_of_mul_min_rpow_le {m a Γ E q : ℝ} (hm : 0 ≤ m) (ha : 0 < a) (hΓ : 0 ≤ Γ)
    (hq : 0 ≤ q) (hE : 0 ≤ E) (h : 0 < m → m * (min a (m / (1 + Γ)) / 2) ^ q ≤ E) :
    m ≤ E / (a / 2) ^ q + E ^ (1 / (1 + q)) * (2 * (1 + Γ)) := by
  have hΓ1 : 0 < 1 + Γ := by linarith
  have h1 : 0 ≤ E / (a / 2) ^ q := div_nonneg hE (Real.rpow_nonneg (by linarith) _)
  have h2 : 0 ≤ E ^ (1 / (1 + q)) * (2 * (1 + Γ)) :=
    mul_nonneg (Real.rpow_nonneg hE _) (by linarith)
  rcases hm.eq_or_lt with h0 | h0
  · linarith
  have hm' := h h0
  rcases le_total a (m / (1 + Γ)) with hcase | hcase
  · rw [min_eq_left hcase] at hm'
    have h3 : m ≤ E / (a / 2) ^ q := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      exact hm'
    linarith
  · rw [min_eq_right hcase, div_div] at hm'
    have hb : 0 < (1 + Γ) * 2 := by linarith
    rw [Real.div_rpow h0.le hb.le, ← mul_div_assoc,
      div_le_iff₀ (Real.rpow_pos_of_pos hb _)] at hm'
    have h4 : m ^ (1 + q) ≤ E * ((1 + Γ) * 2) ^ q := by
      rwa [Real.rpow_add h0, Real.rpow_one]
    have hq1 : 0 < 1 + q := by linarith
    have h5 := Real.rpow_le_rpow (Real.rpow_nonneg h0.le _) h4 (one_div_pos.2 hq1).le
    rw [← Real.rpow_mul h0.le, mul_one_div_cancel hq1.ne', Real.rpow_one,
      Real.mul_rpow hE (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le] at h5
    have h6 : ((1 + Γ) * 2) ^ (q * (1 / (1 + q))) ≤ 2 * (1 + Γ) := by
      have h7 : q * (1 / (1 + q)) ≤ 1 := by
        rw [mul_one_div, div_le_one hq1]
        linarith
      have h8 := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (1 + Γ) * 2 by linarith) h7
      rw [Real.rpow_one] at h8
      linarith
    have h9 := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hE (1 / (1 + q)))
    linarith

/-- If `B` has gradient at most `Γ` on a ball of radius `R` about `x` and the `L^p` norm of `B`
on every ball inside is at most `E`, then `‖B y‖` times a power of the radius is controlled. -/
theorem mul_rpow_le_of_eLpNorm_le {g : EuclideanSpace ℝ (Fin D) → ℂ} {p : ℝ≥0∞} (hp : p ≠ 0)
    (hp' : p ≠ ∞) {y : EuclideanSpace ℝ (Fin D)} {ρ E m : ℝ} (hρ : 0 < ρ) (hE : 0 ≤ E)
    (hm : 0 ≤ m) (hlow : ∀ z ∈ ball y ρ, m / 2 ≤ ‖g z‖)
    (hup : eLpNorm g p (volume.restrict (ball y ρ)) ≤ ENNReal.ofReal E) :
    m * ρ ^ ((D : ℝ) / p.toReal)
      ≤ 2 * E / (volume (ball (0 : EuclideanSpace ℝ (Fin D)) 1)).toReal ^ (1 / p.toReal) := by
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin D)) 1) with hV
  have hVtop : V ≠ ∞ := measure_ball_lt_top.ne
  have hv : 0 < V.toReal := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' hVtop
  have hvol : volume (ball y ρ) = ENNReal.ofReal (ρ ^ D * V.toReal) := by
    rw [Measure.addHaar_ball_of_pos volume y hρ, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (pow_nonneg hρ.le _), ENNReal.ofReal_toReal hVtop]
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hpos : 0 < ρ ^ D * V.toReal := mul_pos (pow_pos hρ _) hv
  have h1 : eLpNorm (fun _ : EuclideanSpace ℝ (Fin D) => m / 2) p (volume.restrict (ball y ρ))
      ≤ eLpNorm g p (volume.restrict (ball y ρ)) := by
    refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_of_nonneg (by linarith)]
    exact hlow z hz
  have hμ : volume.restrict (ball y ρ) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (measure_ball_pos volume _ hρ).ne'
  rw [eLpNorm_const _ hp hμ, Measure.restrict_apply_univ, hvol,
    Real.eNorm_of_nonneg (by linarith : (0 : ℝ) ≤ m / 2),
    ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ m / 2)] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff hE).1 (h1.trans hup)
  rw [Real.mul_rpow (pow_nonneg hρ.le _) hv.le, ← Real.rpow_natCast ρ D,
    ← Real.rpow_mul hρ.le, mul_one_div] at h2
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hv _)]
  linarith

/-- **Uniqueness, `L^p` case.** -/
theorem unique_lp {τ : ℝ} (hτ : 0 < τ) (G : Set (EuclideanSpace ℂ (Fin D)) → ℝ)
    (M : ℕ → ℝ) (hM : Tendsto M atTop atTop) (B : ℕ → EuclideanSpace ℂ (Fin D) → ℂ)
    (hB : ∀ i, ExpGrowth τ G (M i) (B i)) (f : EuclideanSpace ℝ (Fin D) → ℂ)
    (hf : AEStronglyMeasurable f volume) {p : ℝ≥0∞} (hp : 0 < p) (hp' : p < ∞)
    (hLp : ∀ K, IsCompact K → ∃ C c : ℝ, 0 < c ∧ ∀ i,
      eLpNorm (fun y => B i (realPt y) - f y) p (volume.restrict K) ≤
        ENNReal.ofReal (C * Real.exp (-c * M i)))
    (hgrad : ∀ K, IsCompact K → ∃ C : ℝ, ∀ i, ∀ y ∈ K,
      ‖fderiv ℝ (fun y => B i (realPt y)) y‖ ≤ C * (1 + M i) ^ C)
    (x : EuclideanSpace ℝ (Fin D)) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ᵐ y ∂volume.restrict (ball x r), f y = 0) : f =ᵐ[volume] 0 := by
  have hcont : ∀ i, Continuous fun y : EuclideanSpace ℝ (Fin D) => B i (realPt y) :=
    fun i => continuous_comp_realPt hτ (hB i)
  have hdiff : ∀ i, Differentiable ℝ fun y : EuclideanSpace ℝ (Fin D) => B i (realPt y) := by
    intro i y
    have h1 : DifferentiableAt ℂ (B i) (realPt y) :=
      (hB i).holo.differentiableAt ((isOpen_tube D τ).mem_nhds (realPt_mem_tube hτ y))
    have h2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) => realPt y) y := by
      have h3 : IsBoundedLinearMap ℝ (fun y : EuclideanSpace ℝ (Fin D) => realPt y) :=
        { map_add := realPt_add
          map_smul := fun t y => by
            rw [realPt_smul]
            rfl
          bound := ⟨1, one_pos, fun y => by rw [norm_realPt, one_mul]⟩ }
      exact h3.differentiableAt
    exact (h1.restrictScalars ℝ).comp y h2
  have hstep : ∀ R, 0 < R → (∀ᵐ y ∂volume.restrict (ball x R), f y = 0) →
      ∃ R' > R, ∀ᵐ y ∂volume.restrict (ball x R'), f y = 0 := by
    intro R hR hQ
    obtain ⟨CL, cL, hcL, hL⟩ := hLp (closedBall x R) (isCompact_closedBall _ _)
    obtain ⟨Cg, hg⟩ := hgrad (closedBall x R) (isCompact_closedBall _ _)
    set a₀ : ℝ := max Cg 0 with ha₀
    have ha₀0 : 0 ≤ a₀ := le_max_right _ _
    set q : ℝ := (D : ℝ) / p.toReal with hqdef
    have hq : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    have hq1 : 0 < 1 + q := by linarith
    set c : ℝ := cL / (2 * (1 + q)) with hcdef
    have hc : 0 < c := div_pos hcL (by linarith)
    obtain ⟨A, hA0, hA⟩ := exists_one_add_rpow_le_exp ha₀0 hc
    set v : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin D)) 1)).toReal with hv
    set E₀ : ℝ := 2 * max CL 0 / v ^ (1 / p.toReal) with hE₀
    have hE₀0 : 0 ≤ E₀ := div_nonneg (mul_nonneg two_pos.le (le_max_right _ _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    obtain ⟨R', hR', C', hC'⟩ := spread_past hτ G M B hB x hR hc fun s _ hs => by
      set a : ℝ := R - s with hadef
      have ha : 0 < a := by linarith
      refine ⟨E₀ / (a / 2) ^ q + E₀ ^ (1 / (1 + q)) * (2 * A), fun i hi y hy => ?_⟩
      set Γ : ℝ := a₀ * (1 + M i) ^ a₀ with hΓdef
      have hM1 : 1 ≤ 1 + M i := by linarith
      have hΓ : 0 ≤ Γ := mul_nonneg ha₀0 (Real.rpow_nonneg (by linarith) _)
      have hΓbound : ∀ z ∈ closedBall x R,
          ‖fderiv ℝ (fun y => B i (realPt y)) z‖ ≤ Γ := by
        intro z hz
        refine (hg i z hz).trans ?_
        have h1 : Cg * (1 + M i) ^ Cg ≤ a₀ * (1 + M i) ^ Cg :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hM1 (le_max_left _ _)) ha₀0)
      set m : ℝ := ‖B i (realPt y)‖ with hmdef
      set E : ℝ := E₀ * Real.exp (-cL * M i) with hEdef
      have hE : 0 ≤ E := mul_nonneg hE₀0 (Real.exp_pos _).le
      have hkey : 0 < m → m * (min a (m / (1 + Γ)) / 2) ^ q ≤ E := by
        intro hm
        set ρ : ℝ := min a (m / (1 + Γ)) / 2 with hρdef
        have hρ : 0 < ρ := half_pos (lt_min ha (div_pos hm (by linarith)))
        have hyx : dist y x < s := hy
        have hsub : ball y ρ ⊆ ball x R := by
          refine ball_subset_ball' ?_
          have h1 : min a (m / (1 + Γ)) ≤ a := min_le_left _ _
          linarith
        have hlow : ∀ z ∈ ball y ρ, m / 2 ≤ ‖B i (realPt z)‖ := by
          intro z hz
          have hz' : z ∈ closedBall x R := ball_subset_closedBall (hsub hz)
          have hy' : y ∈ closedBall x R := by
            rw [mem_closedBall]
            linarith
          have h1 := (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
            (𝕜 := ℝ) (f := fun y => B i (realPt y)) (fun w _ => hdiff i w) hΓbound hz' hy'
          have h2 : ‖y - z‖ ≤ ρ := by
            rw [← dist_eq_norm, dist_comm]
            exact (mem_ball.1 hz).le
          have h3 : Γ * ρ ≤ m / 2 := by
            have h4 : ρ ≤ m / (1 + Γ) / 2 := by
              have := min_le_right a (m / (1 + Γ))
              linarith
            have h5 : (1 + Γ) * (m / (1 + Γ) / 2) = m / 2 := by
              field_simp
            have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 + Γ by linarith)
            nlinarith
          have h7 := mul_le_mul_of_nonneg_left h2 hΓ
          have h8 := norm_le_norm_add_norm_sub' (B i (realPt y)) (B i (realPt z))
          rw [← hmdef] at h8
          linarith
        have hup : eLpNorm (fun y => B i (realPt y)) p (volume.restrict (ball y ρ))
            ≤ ENNReal.ofReal (max CL 0 * Real.exp (-cL * M i)) := by
          have h1 : eLpNorm (fun y => B i (realPt y)) p (volume.restrict (ball y ρ))
              = eLpNorm (fun y => B i (realPt y) - f y) p (volume.restrict (ball y ρ)) := by
            refine eLpNorm_congr_ae ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hQ] with z hz
            rw [hz, sub_zero]
          rw [h1]
          refine (eLpNorm_mono_measure _ (Measure.restrict_mono
            (hsub.trans ball_subset_closedBall) le_rfl)).trans ((hL i).trans ?_)
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        refine (mul_rpow_le_of_eLpNorm_le hp.ne' hp'.ne hρ
          (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) hm.le hlow hup).trans_eq ?_
        rw [hEdef, hE₀, ← hv]
        ring
      have hmain := le_of_mul_min_rpow_le (norm_nonneg _) ha hΓ hq hE hkey
      have hdec : Real.exp (-cL * M i) ≤ Real.exp (-c * M i) := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg ?_) hi)
        rw [hcdef, div_le_iff₀ (by linarith)]
        have := mul_nonneg hcL.le hq
        linarith
      have h1 : E / (a / 2) ^ q ≤ E₀ / (a / 2) ^ q * Real.exp (-c * M i) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdec hE₀0)
          (Real.rpow_nonneg (by linarith) _)
      have h2 : E ^ (1 / (1 + q)) * (2 * (1 + Γ))
          ≤ E₀ ^ (1 / (1 + q)) * (2 * A) * Real.exp (-c * M i) := by
        have h3 : E ^ (1 / (1 + q))
            = E₀ ^ (1 / (1 + q)) * Real.exp (-c * M i) * Real.exp (-c * M i) := by
          rw [hEdef, Real.mul_rpow hE₀0 (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc (E₀ ^ (1 / (1 + q))),
            ← Real.exp_add]
          congr 2
          rw [hcdef]
          field_simp
          ring
        have h4 : 1 + Γ ≤ A * Real.exp (c * M i) := hA _ hi
        have h5 : Real.exp (-c * M i) * Real.exp (c * M i) = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        have h6 : 0 ≤ E₀ ^ (1 / (1 + q)) * Real.exp (-c * M i) * Real.exp (-c * M i) :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hE₀0 _) (Real.exp_pos _).le)
            (Real.exp_pos _).le
        rw [h3]
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h4 two_pos.le) h6).trans_eq ?_
        calc E₀ ^ (1 / (1 + q)) * Real.exp (-c * M i) * Real.exp (-c * M i)
              * (2 * (A * Real.exp (c * M i)))
            = E₀ ^ (1 / (1 + q)) * (2 * A) * Real.exp (-c * M i)
                * (Real.exp (-c * M i) * Real.exp (c * M i)) := by ring
          _ = _ := by rw [h5, mul_one]
      rw [add_mul]
      exact hmain.trans (add_le_add h1 h2)
    refine ⟨R', hR', ?_⟩
    obtain ⟨CL', cL', hcL', hL'⟩ := hLp (closedBall x R') (isCompact_closedBall _ _)
    set μ := volume.restrict (ball x R') with hμ
    have hfμ : AEStronglyMeasurable f μ := hf.restrict
    have h1 : Tendsto (fun i => eLpNorm (fun y => B i (realPt y) - f y) p μ) atTop (𝓝 0) := by
      have h2 := ENNReal.tendsto_ofReal (tendsto_mul_exp_neg hM CL' hcL')
      rw [ENNReal.ofReal_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
        (fun _ => zero_le) fun i => ?_
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl)).trans
        (hL' i)
    have h3 : Tendsto (fun i => eLpNorm (fun y => B i (realPt y)) p μ) atTop (𝓝 0) := by
      have h4 := ENNReal.Tendsto.mul_const (b := μ Set.univ ^ p.toReal⁻¹)
        (ENNReal.tendsto_ofReal (tendsto_mul_exp_neg hM C' (half_pos hc)))
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
          (by rw [hμ, Measure.restrict_apply_univ]; exact measure_ball_lt_top.ne)))
      rw [ENNReal.ofReal_zero, zero_mul] at h4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hM.eventually_ge_atTop 0] with i hi
      rw [mul_comm]
      refine eLpNorm_le_of_ae_bound (hcont i).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact hC' i hi y hy
    have h5 : Tendsto (fun i => ENNReal.LpAddConst p *
        (eLpNorm (fun y => B i (realPt y)) p μ
          + eLpNorm (fun y => B i (realPt y) - f y) p μ)) atTop (𝓝 0) := by
      have h6 := ENNReal.Tendsto.const_mul (a := ENNReal.LpAddConst p) (h3.add h1)
        (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
      rwa [add_zero, mul_zero] at h6
    have h7 : eLpNorm f p μ = 0 := by
      refine le_antisymm (ge_of_tendsto' h5 fun i => ?_) zero_le
      have h8 := eLpNorm_sub_le' (μ := μ) (p := p) (f := fun y => B i (realPt y))
        (g := fun y => B i (realPt y) - f y)
      have h9 : (fun y => B i (realPt y)) - (fun y => B i (realPt y) - f y) = f := by
        funext y
        simp
      rwa [h9] at h8
    exact (eLpNorm_eq_zero_iff hp.ne').1 h7
  have hall : ∀ ρ, ∀ᵐ y ∂volume.restrict (ball x ρ), f y = 0 := by
    refine forall_radius_of_step (Q := fun ρ => ∀ᵐ y ∂volume.restrict (ball x ρ), f y = 0)
      hr h0 (fun ρ σ h hσ => ae_restrict_of_ae_restrict_of_subset (ball_subset_ball h) hσ)
      (fun R h => ?_) hstep
    have hU : ball x R = ⋃ n : ℕ, ball x (R - 1 / (n + 1)) := by
      refine Set.Subset.antisymm (fun y hy => ?_) (Set.iUnion_subset fun n => ?_)
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball.1 hy))
        exact Set.mem_iUnion.2 ⟨n, mem_ball.2 (by linarith)⟩
      · refine ball_subset_ball (sub_le_self _ (by positivity))
    rw [hU, ae_restrict_iUnion_iff]
    exact fun n => h _ (sub_lt_self _ (by positivity))
  have h1 : ∀ᵐ y ∂volume, ∀ n : ℕ, y ∈ ball x n → f y = 0 :=
    ae_all_iff.2 fun n => (ae_restrict_iff' measurableSet_ball).1 (hall n)
  filter_upwards [h1] with y hy
  obtain ⟨n, hn⟩ := exists_nat_gt (dist y x)
  exact hy n (mem_ball.2 hn)

end NYMomentum.D

end
