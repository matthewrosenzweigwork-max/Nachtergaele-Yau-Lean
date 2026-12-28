module

public import NYMomentum.Lib.L.Ideal

/-!
# The entropy inequality (tex 2042-2068)

With `p_i = e^{-λ_i}/Z` the scalar inequality `t ≤ e^t - 1` gives `log Z ≤ log ∑ e^{x_i} - ∑ p_i (x_i + λ_i)`
for all real `x_i`. For `x_i = ⟨b_i, (-sT + b𝒩) b_i⟩` this is (e:entropy) followed by (e:ideal); with the
coercivity of the exponent it yields (e:bounds).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.L

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- One term of the entropy inequality. -/
theorem gibbs_term {p lam x Z Q : ℝ} (hZ : 0 < Z) (hQ : 0 < Q)
    (hp : p = Real.exp (-lam) / Z ∨ p = 0) :
    p * (x + lam) ≤ Real.exp x / Q - p + p * (Real.log Q - Real.log Z) := by
  rcases hp with hp | hp
  · have hp0 : 0 < p := by rw [hp]; positivity
    have h1 := Real.add_one_le_exp (x + lam + Real.log Z - Real.log Q)
    have h2 : p * Real.exp (x + lam + Real.log Z - Real.log Q) = Real.exp x / Q := by
      rw [hp, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hZ, Real.exp_log hQ, Real.exp_neg]
      field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hp0.le
    rw [h2] at h3
    linarith
  · rw [hp]; simp only [zero_mul, sub_zero, add_zero]; positivity

/-- **The scalar Gibbs inequality.** -/
theorem gibbs_variational {ι : Type*} {p lam x : ι → ℝ} {Z Q : ℝ} (hZ : 0 < Z) (hQ : 0 < Q)
    (hp : ∀ i, p i = Real.exp (-lam i) / Z ∨ p i = 0) (hp1 : HasSum p 1)
    (hx : Summable fun i => Real.exp (x i)) (hxQ : ∑' i, Real.exp (x i) ≤ Q)
    (hs : Summable fun i => p i * (x i + lam i)) :
    Real.log Z ≤ Real.log Q - ∑' i, p i * (x i + lam i) := by
  have h1 := ((hx.hasSum.div_const Q).sub hp1).add (hp1.mul_right (Real.log Q - Real.log Z))
  have h2 := hasSum_le (fun i => gibbs_term hZ hQ (hp i)) hs.hasSum h1
  have h3 : (∑' i, Real.exp (x i)) / Q ≤ 1 := (div_le_one hQ).2 hxQ
  linarith

/-- The eigenvalue is the value of the form. -/
theorem EigenState.lam_eq (hβ : 0 < βs) {W : Interaction d R} {m : Multipliers d L βs}
    {S : Set ℕ} {Γ : DensityMatrix d L} (E : EigenState (localK W m) S Γ) (i : E.Idx)
    {D : Fin i.1 → Fin d → L2 d L i.1} (hD : IsMomentum (E.vec i : L2 d L i.1) D) :
    E.lam i = (localForm W m (E.vec i : L2 d L i.1) (E.vec i : L2 d L i.1) D D).re := by
  rw [E.localForm_vec hβ i hD (E.vec i) hD, inner_self_eq_norm_sq_to_K, E.norm_vec, Complex.re_ofReal_mul]
  simp

/-- Coercivity on the eigenvectors. -/
theorem EigenState.lam_lower (hβ : 0 < βs) {W : Interaction d R} {m : Multipliers d L βs}
    {S : Set ℕ} {Γ : DensityMatrix d L} (E : EigenState (localK W m) S Γ)
    {c₁ C : ℝ} {q : ∀ n, sector d L n → ℝ} (hK : Coercive W m c₁ C q) (i : E.Idx) :
    c₁ * kin (E.vec i : L2 d L i.1) + q i.1 (E.vec i) - C * i.1 ≤ E.lam i := by
  obtain ⟨D, hD⟩ := E.exists_isMomentum hβ i
  have h := hK i.1 (E.vec i) D hD
  rwa [E.norm_vec, one_pow, mul_one, ← E.lam_eq hβ i hD] at h

theorem EigenState.p_or {A : SectorOps d L} {S : Set ℕ} {Γ : DensityMatrix d L} (E : EigenState A S Γ)
    (i : E.Idx) : E.p i = Real.exp (-E.lam i) / E.Z ∨ E.p i = 0 := by
  by_cases h : i.1 ∈ S
  · exact .inl (E.p_of_mem i h)
  · exact .inr (E.p_of_notMem i h)

/-- The comparison weights are summable. -/
theorem EigenState.summable_exp {A : SectorOps d L} {S : Set ℕ} {Γ : DensityMatrix d L}
    (E : EigenState A S Γ) (hD : ∀ i : E.Idx, ∃ D, IsMomentum (E.vec i : L2 d L i.1) D) {s : ℝ}
    (hs : 0 < s) (b : ℝ) :
    Summable fun i : E.Idx => Real.exp (-(s * kin (E.vec i : L2 d L i.1)) + b * i.1) := by
  have h := ideal_sum_lt_top hs b E.b fun n k => hD ⟨n, k⟩
  exact (ENNReal.summable_toReal h.ne).congr fun i => ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- Finiteness of `⟨𝒩⟩`, `⟨T⟩`, `⟨q⟩` and `⟨|K|⟩`, for every `L > 0`. -/
theorem EigenState.summable_of_coercive (hβ : 0 < βs) {W : Interaction d R} {m : Multipliers d L βs}
    {S : Set ℕ} {Γ : DensityMatrix d L} (E : EigenState (localK W m) S Γ)
    {c₁ C : ℝ} (hc₁ : 0 < c₁) {q : ∀ n, sector d L n → ℝ} (hq : ∀ n ψ, 0 ≤ q n ψ)
    (hK : Coercive W m c₁ C q) :
    (Summable fun i => E.p i * i.1) ∧ (Summable fun i => E.p i * kin (E.vec i : L2 d L i.1)) ∧
    (Summable fun i => E.p i * q i.1 (E.vec i)) ∧ (Summable fun i => E.p i * |E.lam i|) := by
  set x : E.Idx → ℝ := fun i => -(c₁ / 2 * kin (E.vec i : L2 d L i.1)) + (C + 1) * i.1 with hx
  have hsx : Summable fun i => Real.exp (x i) :=
    E.summable_exp (E.exists_isMomentum hβ) (half_pos hc₁) (C + 1)
  have hkin (i : E.Idx) : 0 ≤ kin (E.vec i : L2 d L i.1) := kin_nonneg _
  have hlow (i : E.Idx) : c₁ / 2 * kin (E.vec i : L2 d L i.1) + q i.1 (E.vec i) + i.1 ≤
      x i + E.lam i := by
    have := E.lam_lower hβ hK i
    simp only [hx]; linarith
  have hp := E.p_nonneg
  have hn (i : E.Idx) : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  have hq' (i : E.Idx) := hq i.1 (E.vec i)
  have h0 (i : E.Idx) : 0 ≤ x i + E.lam i := by
    have h1 := mul_nonneg (half_pos hc₁).le (hkin i)
    linarith [hlow i, hn i, hq' i]
  have hs : Summable fun i => E.p i * (x i + E.lam i) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (h0 i))
      (fun i => gibbs_term E.Z_pos one_pos (E.p_or i)) ?_
    exact ((hsx.div_const 1).sub E.hasSum_p.summable).add (E.hasSum_p.summable.mul_right _)
  have hN : Summable fun i => E.p i * i.1 := by
    refine hs.of_nonneg_of_le (fun i => mul_nonneg (hp i) (hn i)) fun i =>
      mul_le_mul_of_nonneg_left ?_ (hp i)
    have h1 := mul_nonneg (half_pos hc₁).le (hkin i)
    linarith [hlow i, hq' i]
  have hT : Summable fun i => E.p i * kin (E.vec i : L2 d L i.1) := by
    have h2 : Summable fun i => E.p i * (c₁ / 2 * kin (E.vec i : L2 d L i.1)) := by
      refine hs.of_nonneg_of_le (fun i => mul_nonneg (hp i) (mul_nonneg (half_pos hc₁).le (hkin i)))
        fun i => mul_le_mul_of_nonneg_left ?_ (hp i)
      linarith [hlow i, hq' i, hn i]
    refine (h2.mul_left (2 / c₁)).congr fun i => ?_
    field_simp
  refine ⟨hN, hT, ?_, ?_⟩
  · refine hs.of_nonneg_of_le (fun i => mul_nonneg (hp i) (hq' i)) fun i =>
      mul_le_mul_of_nonneg_left ?_ (hp i)
    have h1 := mul_nonneg (half_pos hc₁).le (hkin i)
    linarith [hlow i, hn i]
  · have h3 : Summable fun i => E.p i * E.lam i := by
      refine ((hs.add (hT.mul_left (c₁ / 2))).sub (hN.mul_left (C + 1))).congr fun i => ?_
      simp only [hx]; ring
    refine h3.abs.congr fun i => ?_
    rw [abs_mul, abs_of_nonneg (hp i)]

/-- (e:bounds), for every `b ∈ ℝ`; canonical and grand-canonical. -/
theorem EigenState.entropy_bound (hβ : 0 < βs) {W : Interaction d R} {m : Multipliers d L βs}
    {S : Set ℕ} {Γ : DensityMatrix d L} (E : EigenState (localK W m) S Γ) (hL : 1 ≤ L)
    {c₁ C : ℝ} (hc₁ : 0 < c₁) {q : ∀ n, sector d L n → ℝ} (hq : ∀ n ψ, 0 ≤ q n ψ)
    (hK : Coercive W m c₁ C q) :
    (Summable fun i => E.p i * i.1) ∧ (Summable fun i => E.p i * kin (E.vec i : L2 d L i.1)) ∧
    (Summable fun i => E.p i * q i.1 (E.vec i)) ∧ (Summable fun i => E.p i * |E.lam i|) ∧
    ∀ b : ℝ, Real.log E.Z ≤ idealC d (c₁ / 2) * Real.exp b * L ^ d
      - (c₁ / 2 * ∑' i, E.p i * kin (E.vec i : L2 d L i.1) + ∑' i, E.p i * q i.1 (E.vec i)
        + (b - C) * ∑' i, E.p i * i.1) := by
  obtain ⟨hN, hT, hQ, hA⟩ := E.summable_of_coercive hβ hc₁ hq hK
  refine ⟨hN, hT, hQ, hA, fun b => ?_⟩
  set x : E.Idx → ℝ := fun i => -(c₁ / 2 * kin (E.vec i : L2 d L i.1)) + b * i.1 with hx
  have hD := E.exists_isMomentum hβ
  have hsx : Summable fun i => Real.exp (x i) := E.summable_exp hD (half_pos hc₁) b
  have hxQ : ∑' i, Real.exp (x i) ≤ Real.exp (idealC d (c₁ / 2) * Real.exp b * L ^ d) := by
    have h := ideal_sum_le (half_pos hc₁) b hL E.b fun n k => hD ⟨n, k⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (Real.exp_pos _).le) hsx] at h
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h
  have hl : Summable fun i => E.p i * E.lam i :=
    hA.of_norm_bounded fun i => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (E.p_nonneg i)]
  have hs : Summable fun i => E.p i * (x i + E.lam i) := by
    refine ((hl.sub (hT.mul_left (c₁ / 2))).add (hN.mul_left b)).congr fun i => ?_
    simp only [hx]; ring
  have h1 := gibbs_variational E.Z_pos (Real.exp_pos _) E.p_or E.hasSum_p hsx hxQ hs
  have h2 := hasSum_le (fun i => ?_)
    (((hT.hasSum.mul_left (c₁ / 2)).add hQ.hasSum).add (hN.hasSum.mul_left (b - C))) hs.hasSum
  · rw [Real.log_exp] at h1
    linarith
  · have h3 := mul_le_mul_of_nonneg_left (E.lam_lower hβ hK i) (E.p_nonneg i)
    simp only [hx]
    linarith

end NYMomentum.L

end
