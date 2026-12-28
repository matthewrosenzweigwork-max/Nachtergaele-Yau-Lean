module

public import NYMomentum.Lib.H.LpConv
public import NYMomentum.Lib.H.ExpSum
public import NYMomentum.Lib.H.CovPull
public import NYMomentum.Lib.G.Corner

/-!
# Products over the four corners

Algebra, exponential sums and exponential convergence for the products of four corner functions.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.H

/-- The product over the four corners. -/
@[expose] noncomputable def four {β : Type*} (a : Bool → Bool → β → ℂ) (x : β) : ℂ :=
  a false false x * a false true x * (a true false x * a true true x)

/-- The mixed difference with one factor of the product replaced by the right side. -/
@[expose] noncomputable def rect {β : Type*} (f a : Bool → Bool → β → ℂ) (x : β) : ℂ :=
  f false false x * a false true x * (a true false x * a true true x)
    - a false false x * f false true x * (a true false x * a true true x)
    - a false false x * a false true x * (f true false x * a true true x)
    + a false false x * a false true x * (a true false x * f true true x)

/-- The rectangle identity with an error term. -/
theorem norm_rect_sub_le {β : Type*} {f a : Bool → Bool → β → ℂ} {V : Bool → Bool → ℝ} {x : β}
    {e S : ℝ} (hf : ∀ i j, ‖f i j x - (V i j : ℂ) * a i j x‖ ≤ e) (ha : ∀ i j, ‖a i j x‖ ≤ S) :
    ‖rect f a x - ((G.mixed V : ℝ) : ℂ) * four a x‖ ≤ 4 * (e * S ^ 3) := by
  have hS : 0 ≤ S := (norm_nonneg _).trans (ha false false)
  have he : 0 ≤ e := (norm_nonneg _).trans (hf false false)
  have key (u p q r : ℂ) (hu : ‖u‖ ≤ e) (hp : ‖p‖ ≤ S) (hq : ‖q‖ ≤ S) (hr : ‖r‖ ≤ S) :
      ‖u * (p * (q * r))‖ ≤ e * S ^ 3 := by
    rw [norm_mul, norm_mul, norm_mul]
    calc _ ≤ e * (S * (S * S)) := by gcongr
      _ = _ := by ring
  have h0 := key _ _ _ _ (hf false false) (ha false true) (ha true false) (ha true true)
  have h1 := key _ _ _ _ (hf false true) (ha false false) (ha true false) (ha true true)
  have h2 := key _ _ _ _ (hf true false) (ha false false) (ha false true) (ha true true)
  have h3 := key _ _ _ _ (hf true true) (ha false false) (ha false true) (ha true false)
  set t0 := (f false false x - (V false false : ℂ) * a false false x) *
    (a false true x * (a true false x * a true true x))
  set t1 := (f false true x - (V false true : ℂ) * a false true x) *
    (a false false x * (a true false x * a true true x))
  set t2 := (f true false x - (V true false : ℂ) * a true false x) *
    (a false false x * (a false true x * a true true x))
  set t3 := (f true true x - (V true true : ℂ) * a true true x) *
    (a false false x * (a false true x * a true false x))
  have e1 : rect f a x - ((G.mixed V : ℝ) : ℂ) * four a x = t0 - t1 - t2 + t3 := by
    simp only [rect, four, G.mixed, t0, t1, t2, t3]
    push_cast
    ring
  rw [e1]
  have b1 := norm_add_le (t0 - t1 - t2) t3
  have b2 := norm_sub_le (t0 - t1) t2
  have b3 := norm_sub_le t0 t1
  linarith

variable {N : ℕ}

theorem ExpSum.mono {Q A A' : ℝ} {B : EuclideanSpace ℂ (Fin N) → ℂ} (h : ExpSum Q A B)
    (hA : A ≤ A') : ExpSum Q A' B := by
  obtain ⟨ι, i, c, q, h1, h2, h3, h4⟩ := h
  exact ⟨ι, i, c, q, h1, h2, h3.trans hA, h4⟩

theorem expSum_four {Q S : ℝ} {a : Bool → Bool → EuclideanSpace ℂ (Fin N) → ℂ}
    (ha : ∀ i j, ExpSum Q S (a i j)) : ExpSum (4 * Q) (S ^ 4) (four a) := by
  have h := ((ha false false).mul (ha false true)).mul ((ha true false).mul (ha true true))
  have e1 : Q + Q + (Q + Q) = 4 * Q := by ring
  have e2 : S * S * (S * S) = S ^ 4 := by ring
  rw [e1, e2] at h
  exact h

theorem expSum_rect {Q S : ℝ} {f a : Bool → Bool → EuclideanSpace ℂ (Fin N) → ℂ}
    (hf : ∀ i j, ExpSum Q S (f i j)) (ha : ∀ i j, ExpSum Q S (a i j)) :
    ExpSum (4 * Q) (4 * S ^ 4) (rect f a) := by
  have h0 := ((hf false false).mul (ha false true)).mul ((ha true false).mul (ha true true))
  have h1 := ((ha false false).mul (hf false true)).mul ((ha true false).mul (ha true true))
  have h2 := ((ha false false).mul (ha false true)).mul ((hf true false).mul (ha true true))
  have h3 := ((ha false false).mul (ha false true)).mul ((ha true false).mul (hf true true))
  have h := ((h0.sub h1).sub h2).add h3
  have e1 : Q + Q + (Q + Q) = 4 * Q := by ring
  have e2 : S * S * (S * S) + S * S * (S * S) + S * S * (S * S) + S * S * (S * S) = 4 * S ^ 4 := by
    ring
  rw [e1, e2] at h
  exact h

instance holder221 : ENNReal.HolderTriple 2 2 1 where
  inv_add_inv_eq_inv := by rw [inv_one, ENNReal.inv_two_add_inv_two]

instance holder112 : ENNReal.HolderTriple 1 1 (1 / 2) where
  inv_add_inv_eq_inv := by rw [inv_one, one_div, inv_inv, one_add_one_eq_two]

theorem ExpConv.four {α : Type*} [MeasurableSpace α] {μ : Measure α} {M : ℕ → ℝ}
    (hM : ∀ i, 0 ≤ M i) {u : ℕ → Bool → Bool → α → ℂ} {f : Bool → Bool → α → ℂ}
    (h : ∀ k j, ExpConv M μ 2 (fun i => u i k j) (f k j)) :
    ExpConv M μ (1 / 2) (fun i => H.four (u i)) (H.four f) :=
  ((h false false).mul hM (r := 1) (h false true)).mul hM (r := 1 / 2)
    ((h true false).mul hM (r := 1) (h true true))

/-- A limit of exponentially small functions vanishes. -/
theorem ExpConv.ae_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) {p : ℝ≥0∞} (hp : p ≠ 0) {u : ℕ → α → ℂ} {f : α → ℂ}
    (h : ExpConv M μ p u f) {C' c' : ℝ} (hc' : 0 < c')
    (hu : ∀ᶠ i in atTop, ∀ᵐ x ∂μ, ‖u i x‖ ≤ C' * Real.exp (-c' * M i)) : f =ᵐ[μ] 0 := by
  obtain ⟨u1, u2, u3, C, c, hC, hc, u4⟩ := h
  have hlim (B : ℝ) {b : ℝ} (hb : 0 < b) :
      Tendsto (fun i => ENNReal.ofReal (B * Real.exp (-b * M i))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => -b * M i) atTop atBot :=
      hM.const_mul_atTop_of_neg (neg_lt_zero.2 hb)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul B
    rw [mul_zero] at h2
    simpa using ENNReal.tendsto_ofReal h2
  set κ := ENNReal.LpAddConst p with hκ
  have hκt : κ ≠ ∞ := (ENNReal.LpAddConst_lt_top p).ne
  set m := μ Set.univ ^ p.toReal⁻¹ with hm
  have hmt : m ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (measure_ne_top _ _)
  have hb : ∀ᶠ i in atTop, eLpNorm f p μ ≤ κ * (m * ENNReal.ofReal (C' * Real.exp (-c' * M i)) +
      ENNReal.ofReal (C * Real.exp (-c * M i))) := by
    filter_upwards [hu] with i hi
    have e : f = u i + -(fun x => u i x - f x) := by
      funext x; simp
    have h1 := eLpNorm_add_le' (f := u i) (g := -(fun x => u i x - f x)) (μ := μ) p
    rw [← e, eLpNorm_neg] at h1
    refine h1.trans ?_
    gcongr
    · exact eLpNorm_le_of_ae_bound (u1 i) hi
    · exact u4 i
  have h0 : Tendsto (fun i => κ * (m * ENNReal.ofReal (C' * Real.exp (-c' * M i)) +
      ENNReal.ofReal (C * Real.exp (-c * M i)))) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (hlim C' hc') (Or.inr hmt)
    have h2 := ENNReal.Tendsto.const_mul (h1.add (hlim C hc)) (Or.inr hκt)
    simpa using h2
  have h3 : eLpNorm f p μ = 0 := le_antisymm (ge_of_tendsto h0 hb) bot_le
  exact (eLpNorm_eq_zero_iff hp).1 h3

variable {d : ℕ} {L : ℝ} {n : ℕ} [Fact (0 < L)]

/-- Pullbacks of an exponentially convergent sequence. -/
theorem expConv_pull {ι : Fin n → Fin N} (hι : Function.Injective ι)
    {K : Set (EuclideanSpace ℝ (Fin (N * d)))} (hK : IsCompact K) {M : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    {u : ℕ → Config d L n → ℂ} (hu : ∀ i, Continuous (u i)) (ψ : L2 d L n)
    (h : ∀ i, eLpNorm (fun X => u i X - ψ X) 2 volume ≤ ENNReal.ofReal (Real.exp (-c * M i))) :
    ExpConv M (volume.restrict K) 2 (fun i y => u i (cov d L N y ∘ ι))
      fun y => ψ (cov d L N y ∘ ι) := by
  obtain ⟨C, hC, hb⟩ := exists_eLpNorm_pull_le (L := L) hι hK
  have hψ := (Lp.memLp ψ)
  have h1 := hb ψ hψ.aestronglyMeasurable
  refine ⟨fun i => (hb (u i) (hu i).aestronglyMeasurable).1, h1.1,
    h1.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hψ.eLpNorm_lt_top), C, c, hC, hc,
    fun i => ?_⟩
  refine (hb (fun X => u i X - ψ X)
    ((hu i).aestronglyMeasurable.sub hψ.aestronglyMeasurable)).2.trans ?_
  rw [ENNReal.ofReal_mul hC]
  gcongr
  exact h i

end NYMomentum.H

end
