module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import TauCeti.Analysis.Complex.Approximation.BernsteinEllipse
public import NYMomentum.Lib.D.RealPoints

/-!
# Spreading of exponential smallness

A holomorphic family of exponential growth on a tube which is exponentially small on a real
ball is exponentially small, with half the rate, on a uniformly larger ball. The proof compares
with Taylor polynomials of degree proportional to the growth parameter and uses Bernstein's
growth lemma on an interval.
-/

open Metric

public section

namespace NYMomentum.D

/-- Taylor polynomials of a function bounded on a disc of radius `2h` approximate it on the disc
of radius `h` with a geometric error. -/
theorem exists_polynomial_approx {f : ℂ → ℂ} {h Q : ℝ} (hh : 0 < h) (hQ : 0 ≤ Q)
    (hf : DifferentiableOn ℂ f (closedBall 0 (2 * h)))
    (hb : ∀ z ∈ closedBall (0 : ℂ) (2 * h), ‖f z‖ ≤ Q) (N : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ N ∧
      ∀ z : ℂ, ‖z‖ ≤ h → ‖f z - P.eval z‖ ≤ Q * (1 / 2) ^ N := by
  have h2 : 0 < 2 * h := by linarith
  set a : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 with ha
  have hcoeff : ∀ n, ‖a n‖ ≤ Q / (2 * h) ^ n := by
    intro n
    have hd : DiffContOnCl ℂ f (ball 0 (2 * h)) := by
      refine ⟨hf.mono ball_subset_closedBall, ?_⟩
      rw [closure_ball _ h2.ne']
      exact hf.continuousOn
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n h2 hd
      fun z hz => hb z (sphere_subset_closedBall hz)
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [ha]
    simp only [norm_mul, norm_inv, Complex.norm_natCast]
    rw [inv_mul_le_iff₀ hfac, ← mul_div_assoc]
    exact h1
  refine ⟨∑ n ∈ Finset.range (N + 1), Polynomial.C (a n) * Polynomial.X ^ n, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.le_of_lt_succ (Finset.mem_range.1 hn)
  intro z hz
  have hzball : z ∈ ball (0 : ℂ) (2 * h) := by
    rw [mem_ball_zero_iff]
    linarith
  have hsum : HasSum (fun n => a n * z ^ n) (f z) := by
    have h1 := Complex.hasSum_taylorSeries_on_ball (hf.mono ball_subset_closedBall) hzball
    refine h1.congr_fun fun n => ?_
    simp only [ha, smul_eq_mul, sub_zero]
    ring
  have heval : (∑ n ∈ Finset.range (N + 1), Polynomial.C (a n) * Polynomial.X ^ n).eval z
      = ∑ n ∈ Finset.range (N + 1), a n * z ^ n := by
    simp [Polynomial.eval_finsetSum]
  have htail : HasSum (fun n => a (n + (N + 1)) * z ^ (n + (N + 1)))
      (f z - ∑ n ∈ Finset.range (N + 1), a n * z ^ n) :=
    (hasSum_nat_add_iff' (f := fun n => a n * z ^ n) (N + 1)).2 hsum
  have hgeo : HasSum (fun n : ℕ => Q * (1 / 2) ^ (N + 1) * (1 / 2) ^ n) (Q * (1 / 2) ^ N) := by
    have h1 := hasSum_geometric_two.mul_left (Q * (1 / 2) ^ (N + 1))
    have h2' : Q * (1 / 2) ^ (N + 1) * 2 = Q * (1 / 2) ^ N := by
      rw [pow_succ]
      ring
    rwa [h2'] at h1
  rw [heval, ← htail.tsum_eq]
  refine tsum_of_norm_bounded hgeo fun n => ?_
  rw [show Q * (1 / 2) ^ (N + 1) * (1 / 2 : ℝ) ^ n = Q * (1 / 2) ^ (N + 1 + n) by
    rw [pow_add (1 / 2 : ℝ) (N + 1) n, mul_assoc], norm_mul, norm_pow]
  have hz' : ‖z‖ ^ (n + (N + 1)) ≤ h ^ (n + (N + 1)) :=
    pow_le_pow_left₀ (norm_nonneg _) hz _
  calc ‖a (n + (N + 1))‖ * ‖z‖ ^ (n + (N + 1))
      ≤ Q / (2 * h) ^ (n + (N + 1)) * h ^ (n + (N + 1)) :=
        mul_le_mul (hcoeff _) hz' (pow_nonneg (norm_nonneg _) _)
          (div_nonneg hQ (pow_nonneg h2.le _))
    _ = Q * (1 / 2) ^ (N + 1 + n) := by
        rw [show N + 1 + n = n + (N + 1) by ring, mul_pow, div_pow, one_pow]
        field_simp

/-- Bernstein's growth lemma transported to the interval `[-h, 0]` and evaluated to its right. -/
theorem norm_eval_right_le {P : Polynomial ℂ} {N : ℕ} (hP : P.natDegree ≤ N) {h S W : ℝ}
    (hh : 0 < h) (hW : 1 ≤ W) (hS : ∀ t ∈ Set.Icc (-h) 0, ‖P.eval (t : ℂ)‖ ≤ S)
    {t : ℝ} (ht : 0 ≤ t) (htW : 1 + 2 * t / h ≤ (W + W⁻¹) / 2) :
    ‖P.eval (t : ℂ)‖ ≤ W ^ N * S := by
  have hcont : ContinuousOn (fun w : ℝ => (w + w⁻¹) / 2) (Set.Icc 1 W) := by
    refine (continuousOn_id.add (continuousOn_id.inv₀ fun w hw => ?_)).div_const 2
    exact (lt_of_lt_of_le one_pos hw.1).ne'
  have hs1 : (1 : ℝ) ≤ 1 + 2 * t / h := by
    have : 0 ≤ 2 * t / h := by positivity
    linarith
  obtain ⟨w, hw, hws⟩ := intermediate_value_Icc hW hcont
    (show 1 + 2 * t / h ∈ Set.Icc ((1 + (1 : ℝ)⁻¹) / 2) ((W + W⁻¹) / 2) from
      ⟨by norm_num; linarith [hs1], htW⟩)
  set q : Polynomial ℂ := P.comp (Polynomial.C ((h / 2 : ℝ) : ℂ) * (Polynomial.X - 1)) with hq
  have hqdeg : q.natDegree ≤ N := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have h1 : (Polynomial.C ((h / 2 : ℝ) : ℂ) * (Polynomial.X - 1)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      exact (Polynomial.natDegree_X_sub_C_le (1 : ℂ)).trans le_rfl
    calc _ ≤ N * 1 := Nat.mul_le_mul hP h1
      _ = N := mul_one N
  have hqeval : ∀ s : ℝ, q.eval (s : ℂ) = P.eval ((h / 2 * (s - 1) : ℝ) : ℂ) := by
    intro s
    simp [hq, Polynomial.eval_comp]
  have hqb : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ‖q.eval (s : ℂ)‖ ≤ S := by
    intro s hs
    rw [hqeval]
    refine hS _ ⟨?_, ?_⟩
    · nlinarith [hs.1]
    · nlinarith [hs.2]
  have hw0 : 0 ≤ w := zero_le_one.trans hw.1
  have hnw : ‖(w : ℂ)‖ = w := by rw [Complex.norm_real, Real.norm_of_nonneg hw0]
  have key := q.norm_eval_joukowski_le_of_one_le_norm hqdeg hqb (w := (w : ℂ))
    (by rw [hnw]; exact hw.1)
  have hj : ((w : ℂ) + (w : ℂ)⁻¹) / 2 = ((1 + 2 * t / h : ℝ) : ℂ) := by
    rw [← hws]
    push_cast
    ring
  have ht' : h / 2 * (1 + 2 * t / h - 1) = t := by
    field_simp
    ring
  rw [hj, hqeval, ht', hnw] at key
  refine key.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hw.2 N) ?_)
  exact (norm_nonneg _).trans (hS 0 ⟨by linarith, le_rfl⟩)

/-- The one-variable spreading estimate: smallness of `f` on `[-h, 0)` propagates to `[0, δ]`. -/
theorem norm_le_of_small_left {f : ℂ → ℂ} {h c C₀ C M t : ℝ} (hh : 0 < h) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall 0 (2 * h)))
    (hb : ∀ z ∈ closedBall (0 : ℂ) (2 * h), ‖f z‖ ≤ C₀ * Real.exp (C₀ * M))
    (hs : ∀ s ∈ Set.Ico (-h) 0, ‖f (s : ℂ)‖ ≤ C * Real.exp (-c * M))
    (ht : 0 ≤ t) (hth : t ≤ h)
    (htW : 1 + 2 * t / h ≤
      (Real.exp (c / (2 * ((C₀ + c) / Real.log 2)))
        + (Real.exp (c / (2 * ((C₀ + c) / Real.log 2))))⁻¹) / 2) :
    ‖f (t : ℂ)‖ ≤ (C₀ + (C + C₀) * Real.exp (c / (2 * ((C₀ + c) / Real.log 2))))
      * Real.exp (-(c / 2) * M) := by
  set A : ℝ := (C₀ + c) / Real.log 2 with hA
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA0 : 0 < A := div_pos (by linarith) hlog
  set W : ℝ := Real.exp (c / (2 * A)) with hWdef
  have hW : 1 ≤ W := Real.one_le_exp (by positivity)
  set N : ℕ := ⌈A * M⌉₊ with hN
  have hN1 : A * M ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ A * M + 1 := (Nat.ceil_lt_add_one (mul_nonneg hA0.le hM)).le
  obtain ⟨P, hPdeg, hP⟩ := exists_polynomial_approx hh
    (mul_nonneg hC₀ (Real.exp_pos _).le) hf hb N
  have herr : C₀ * Real.exp (C₀ * M) * (1 / 2) ^ N ≤ C₀ * Real.exp (-c * M) := by
    have h2 : ((1 : ℝ) / 2) ^ N = Real.exp (-(N * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, one_div, inv_pow]
    rw [h2, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀
    have h3 : (C₀ + c) * M ≤ N * Real.log 2 := by
      have h4 := mul_le_mul_of_nonneg_right hN1 hlog.le
      have h5 : A * M * Real.log 2 = (C₀ + c) * M := by
        rw [hA]
        field_simp
      linarith
    linarith
  have hIco : ∀ s ∈ Set.Ico (-h) 0, ‖P.eval (s : ℂ)‖ ≤ (C + C₀) * Real.exp (-c * M) := by
    intro s hs'
    have hsn : ‖(s : ℂ)‖ ≤ h := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨hs'.1, hs'.2.le.trans hh.le⟩
    have h1 := hP (s : ℂ) hsn
    have h2 := norm_le_norm_add_norm_sub (f (s : ℂ)) (P.eval (s : ℂ))
    have h3 := hs s hs'
    linarith
  have hIcc : ∀ s ∈ Set.Icc (-h) 0, ‖P.eval (s : ℂ)‖ ≤ (C + C₀) * Real.exp (-c * M) := by
    have hclosed : IsClosed {s : ℝ | ‖P.eval (s : ℂ)‖ ≤ (C + C₀) * Real.exp (-c * M)} :=
      isClosed_le (P.continuous.comp Complex.continuous_ofReal).norm continuous_const
    have h1 := closure_minimal (t := {s : ℝ | ‖P.eval (s : ℂ)‖ ≤ (C + C₀) * Real.exp (-c * M)})
      hIco hclosed
    rw [closure_Ico (by linarith : (-h : ℝ) ≠ 0)] at h1
    exact h1
  have hPt := norm_eval_right_le hPdeg hh hW hIcc ht htW
  have hWN : W ^ N ≤ Real.exp (c / (2 * A)) * Real.exp (c / 2 * M) := by
    rw [hWdef, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right hN2 (show 0 ≤ c / (2 * A) by positivity)
    have h2 : (A * M + 1) * (c / (2 * A)) = c / (2 * A) + c / 2 * M := by
      field_simp
      ring
    linarith
  have htn : ‖(t : ℂ)‖ ≤ h := by
    rwa [Complex.norm_real, Real.norm_of_nonneg ht]
  have hfP := hP (t : ℂ) htn
  have htri := norm_le_norm_add_norm_sub' (f (t : ℂ)) (P.eval (t : ℂ))
  have hexp : Real.exp (-c * M) ≤ Real.exp (-(c / 2) * M) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have hS0 : 0 ≤ (C + C₀) * Real.exp (-c * M) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hP2 : ‖P.eval (t : ℂ)‖ ≤ (C + C₀) * W * Real.exp (-(c / 2) * M) := by
    refine hPt.trans ((mul_le_mul_of_nonneg_right hWN hS0).trans_eq ?_)
    have h1 : Real.exp (c / 2 * M) * Real.exp (-c * M) = Real.exp (-(c / 2) * M) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← h1, ← hWdef]
    ring
  have h4 : C₀ * Real.exp (-c * M) ≤ C₀ * Real.exp (-(c / 2) * M) :=
    mul_le_mul_of_nonneg_left hexp hC₀
  rw [add_mul]
  linarith

/-- **Spreading of smallness** (the Lib form of `lem:spread`). -/
theorem spread {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) {c τ r₀ r₁ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hr₀ : 0 < r₀) (G : Set (EuclideanSpace ℂ (Fin D)) → ℝ) :
    ∃ δ > 0, ∀ (ι : Type) (M : ι → ℝ) (B : ι → EuclideanSpace ℂ (Fin D) → ℂ), (∀ i, 0 ≤ M i) →
      (∀ i, ExpGrowth τ G (M i) (B i)) → ∀ r ∈ Set.Icc r₀ r₁, ∀ C : ℝ,
      (∀ i, ∀ y ∈ Metric.ball x r, ‖B i (realPt y)‖ ≤ C * Real.exp (-c * M i)) →
      ∃ C' > 0, ∀ i, ∀ y ∈ Metric.ball x (r + δ),
        ‖B i (realPt y)‖ ≤ C' * Real.exp (-(c / 2) * M i) := by
  set h : ℝ := min (r₀ / 2) (τ / 4) with hhdef
  have hh : 0 < h := lt_min (by linarith) (by linarith)
  have hhr : h ≤ r₀ / 2 := min_le_left _ _
  have hhτ : h ≤ τ / 4 := min_le_right _ _
  set K : Set (EuclideanSpace ℂ (Fin D)) := closedBall (realPt x) (r₁ + 2 * h) ∩
    {z | ‖(WithLp.toLp 2 fun i => (z i).im : EuclideanSpace ℝ (Fin D))‖ ≤ τ / 2} with hKdef
  have hKc : IsCompact K := by
    refine (isCompact_closedBall _ _).inter_right (isClosed_le ?_ continuous_const)
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).norm
    exact Complex.continuous_im.comp (PiLp.continuous_apply 2 _ i)
  have hKt : K ⊆ tube D τ := by
    intro z hz
    have h1 : ‖(WithLp.toLp 2 fun i => (z i).im : EuclideanSpace ℝ (Fin D))‖ ≤ τ / 2 := hz.2
    change ‖(WithLp.toLp 2 fun i => (z i).im : EuclideanSpace ℝ (Fin D))‖ < τ
    linarith
  set C₀ : ℝ := max (G K) 0 with hC₀def
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  set W : ℝ := Real.exp (c / (2 * ((C₀ + c) / Real.log 2))) with hWdef
  have hW : 1 < W := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 0 < C₀ + c := by linarith
    exact Real.one_lt_exp_iff.2 (by positivity)
  have hW2 : 1 < (W + W⁻¹) / 2 := by
    have hW0 : 0 < W := one_pos.trans hW
    have h1 : W + W⁻¹ - 2 = (W - 1) ^ 2 / W := by
      field_simp
      ring
    have h2 : 0 < (W - 1) ^ 2 / W := div_pos (pow_pos (by linarith) 2) hW0
    linarith
  set δ : ℝ := min h (h * ((W + W⁻¹) / 2 - 1) / 2) with hδdef
  have hδ : 0 < δ := lt_min hh (div_pos (mul_pos hh (by linarith)) two_pos)
  refine ⟨δ, hδ, fun ι M B hM hB r hr C hsmall => ?_⟩
  set C₁ : ℝ := max C 0 with hC₁def
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr.1
  have hsmall' : ∀ i, ∀ y ∈ Metric.ball x r, ‖B i (realPt y)‖ ≤ C₁ * Real.exp (-c * M i) :=
    fun i y hy => (hsmall i y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hW0 : 0 ≤ W := (zero_le_one.trans hW.le)
  set C₂ : ℝ := C₀ + (C₁ + C₀) * W with hC₂def
  have hC₂ : 0 ≤ C₂ := add_nonneg hC₀ (mul_nonneg (add_nonneg hC₁ hC₀) hW0)
  refine ⟨C₁ + C₂ + 1, by linarith, fun i y hy => ?_⟩
  have hexp : Real.exp (-c * M i) ≤ Real.exp (-(c / 2) * M i) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith [hM i]
  by_cases hyr : y ∈ Metric.ball x r
  · refine (hsmall' i y hyr).trans ((mul_le_mul_of_nonneg_left hexp hC₁).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hyd : r ≤ ‖y - x‖ := by
    rw [mem_ball_iff_norm, not_lt] at hyr
    exact hyr
  have hyd' : ‖y - x‖ < r + δ := mem_ball_iff_norm.1 hy
  set e : EuclideanSpace ℝ (Fin D) := ‖y - x‖⁻¹ • (y - x) with hedef
  have hn0 : 0 < ‖y - x‖ := lt_of_lt_of_le hr0 hyd
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']
  set t : ℝ := ‖y - x‖ - r with htdef
  have ht : 0 ≤ t := by linarith
  have htδ : t ≤ δ := by linarith
  have hline : ∀ s : ℝ, realPt (x + r • e) + (s : ℂ) • realPt e = realPt (x + (r + s) • e) := by
    intro s
    rw [← realPt_smul, ← realPt_add, add_smul, add_assoc]
  have hyt : y = x + (r + t) • e := by
    have h1 : r + t = ‖y - x‖ := by
      rw [htdef]
      ring
    rw [h1, hedef, smul_inv_smul₀ hn0.ne', add_sub_cancel]
  set f : ℂ → ℂ := fun ζ => B i (realPt (x + r • e) + ζ • realPt e) with hfdef
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) (2 * h), realPt (x + r • e) + ζ • realPt e ∈ K := by
    intro ζ hζ
    rw [mem_closedBall_zero_iff] at hζ
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_iff_norm, realPt_add, add_assoc, add_sub_cancel_left]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖realPt (r • e)‖ = r := by
        rw [norm_realPt, norm_smul r e, he, mul_one, Real.norm_of_nonneg hr0.le]
      have h2 : ‖ζ • realPt e‖ = ‖ζ‖ := by rw [norm_smul ζ (realPt e), norm_realPt, he, mul_one]
      rw [h1, h2]
      exact add_le_add hr.2 hζ
    · change ‖(WithLp.toLp 2 fun j => ((realPt (x + r • e) + ζ • realPt e) j).im :
        EuclideanSpace ℝ (Fin D))‖ ≤ τ / 2
      rw [norm_im_line, he, mul_one]
      exact (Complex.abs_im_le_norm ζ).trans (by linarith)
  have hfd : DifferentiableOn ℂ f (closedBall 0 (2 * h)) := by
    refine (hB i).holo.comp ?_ fun ζ hζ => hKt (hmem ζ hζ)
    exact ((differentiable_id.smul_const (realPt e)).const_add _).differentiableOn
  have hfb : ∀ ζ ∈ closedBall (0 : ℂ) (2 * h), ‖f ζ‖ ≤ C₀ * Real.exp (C₀ * M i) := by
    intro ζ hζ
    have h1 := (hB i).growth K hKt hKc _ (hmem ζ hζ)
    have h2 : (0 : ℝ) ≤ G K := by
      by_contra hneg
      exact absurd ((norm_nonneg _).trans h1)
        (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hneg) (Real.exp_pos _)))
    have h3 : C₀ = G K := max_eq_left h2
    rw [h3]
    exact h1
  have hfs : ∀ s ∈ Set.Ico (-h) 0, ‖f (s : ℂ)‖ ≤ C₁ * Real.exp (-c * M i) := by
    intro s hs
    have hrs : 0 ≤ r + s := by linarith [hs.1, hr.1]
    have h1 : x + (r + s) • e ∈ Metric.ball x r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, he, mul_one,
        Real.norm_of_nonneg hrs]
      linarith [hs.2]
    have h2 := hsmall' i _ h1
    rw [← hline s] at h2
    exact h2
  have htW : 1 + 2 * t / h ≤ (W + W⁻¹) / 2 := by
    have h1 : t ≤ h * ((W + W⁻¹) / 2 - 1) / 2 := htδ.trans (min_le_right _ _)
    have h2 : 2 * t / h ≤ (W + W⁻¹) / 2 - 1 := by
      rw [div_le_iff₀ hh]
      nlinarith
    linarith
  have key := norm_le_of_small_left (f := f) hh hc hC₀ hC₁ (hM i) hfd hfb hfs ht
    (htδ.trans (min_le_left _ _)) htW
  have hft : f (t : ℂ) = B i (realPt y) := by
    simp only [hfdef]
    rw [hline, ← hyt]
  rw [hft, ← hWdef] at key
  exact key.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

end NYMomentum.D

end
