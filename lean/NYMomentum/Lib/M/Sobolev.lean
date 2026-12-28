module

public import NYMomentum.Lib.M.TorusSmooth

/-!
# Sobolev bounds for eigenfunctions

Multiplication by a smooth function is bounded in every Sobolev norm on the configuration torus.
Hence the Sobolev norms of an eigenfunction of `a |P|² + V` are bounded by powers of the
eigenvalue (elliptic regularity, 2688-2692).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

theorem mul_le_sq_add_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · calc x * y ≤ y * y := by gcongr
      _ = y ^ 2 := (sq y).symm
      _ ≤ _ := le_add_self
  · calc x * y ≤ x * x := by gcongr
      _ = x ^ 2 := (sq x).symm
      _ ≤ _ := le_self_add

theorem add_sq_le (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2) := by
  calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
    _ ≤ x ^ 2 + y ^ 2 + 2 * (x ^ 2 + y ^ 2) := by gcongr; exact mul_le_sq_add_sq x y
    _ = 3 * (x ^ 2 + y ^ 2) := by ring
    _ ≤ _ := by gcongr; norm_num

/-- Young's inequality for a convolution of a summable and a square summable sequence. -/
theorem tsum_conv_sq_le {G : Type*} [AddCommGroup G] (a g : G → ℝ≥0∞) :
    ∑' K, (∑' Q, a Q * g (K - Q)) ^ 2 ≤ 2 * (∑' Q, a Q) ^ 2 * ∑' K, g K ^ 2 := by
  have h1 (K : G) : (∑' Q, a Q * g (K - Q)) ^ 2 ≤
      2 * (∑' Q, a Q) * ∑' Q, a Q * g (K - Q) ^ 2 := by
    calc (∑' Q, a Q * g (K - Q)) ^ 2
        = ∑' Q, ∑' Q', a Q * a Q' * (g (K - Q) * g (K - Q')) := by
          rw [sq, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun Q => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun Q' => by ring
      _ ≤ ∑' Q, ∑' Q', (a Q' * (a Q * g (K - Q) ^ 2) + a Q * (a Q' * g (K - Q') ^ 2)) := by
          refine tsum_le_tsum fun Q => tsum_le_tsum fun Q' => ?_
          refine (mul_le_mul_right (mul_le_sq_add_sq _ _) _).trans_eq ?_
          ring
      _ = _ := by
          simp_rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, mul_assoc,
            ENNReal.tsum_mul_left]
          ring
  calc ∑' K, (∑' Q, a Q * g (K - Q)) ^ 2
      ≤ ∑' K, 2 * (∑' Q, a Q) * ∑' Q, a Q * g (K - Q) ^ 2 := tsum_le_tsum h1
    _ = 2 * (∑' Q, a Q) * ∑' Q, a Q * ∑' K, g (K - Q) ^ 2 := by
        rw [ENNReal.tsum_mul_left, tsum_comm]
        simp_rw [ENNReal.tsum_mul_left]
    _ = _ := by
        have h2 (Q : G) : ∑' K, g (K - Q) ^ 2 = ∑' K, g K ^ 2 :=
          (Equiv.subRight Q).tsum_eq fun K => g K ^ 2
        simp_rw [h2, ENNReal.tsum_mul_right]
        ring

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The weight `(1 + |K|²)^s`. -/
@[expose] noncomputable def wt (L : ℝ) (s : ℕ) (K : Fin n → Mode d) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + C.sqMom L K) ^ s)

/-- The square of the Sobolev norm of order `2 s`. -/
@[expose] noncomputable def sob (s : ℕ) (ψ : L2 d L n) : ℝ≥0∞ :=
  ∑' K, (wt L s K * ‖coeff ψ K‖ₑ) ^ 2

theorem sob_zero (ψ : L2 d L n) : sob 0 ψ = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  have h := C.hasSum_norm_coeff_sq ψ
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun K => by positivity) h.summable, sob]
  refine tsum_congr fun K => ?_
  rw [wt, pow_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [Fact (0 < L)] in
/-- Peetre's inequality. -/
theorem wt_le (s : ℕ) (K Q : Fin n → Mode d) :
    wt L s K ≤ ENNReal.ofReal (2 ^ s) * (wt L s Q * wt L s (K - Q)) := by
  have h0 (K : Fin n → Mode d) : 0 ≤ C.sqMom L K := C.sqMom_nonneg K
  have h1 : C.sqMom L K ≤ 2 * C.sqMom L Q + 2 * C.sqMom L (K - Q) := by
    simp only [← norm_sq_momentum_eq_sqMom, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : momentum L (K j) = momentum L (Q j) + momentum L ((K - Q) j) := by
      ext i
      simp only [momentum, PiLp.add_apply, Pi.sub_apply, Int.cast_sub]
      ring
    rw [h2]
    have h3 := norm_add_le (momentum L (Q j)) (momentum L ((K - Q) j))
    nlinarith [sq_nonneg (‖momentum L (Q j)‖ - ‖momentum L ((K - Q) j)‖),
      norm_nonneg (momentum L (Q j) + momentum L ((K - Q) j)), norm_nonneg (momentum L (Q j)),
      norm_nonneg (momentum L ((K - Q) j))]
  have hK := h0 K; have hQ := h0 Q; have hKQ := h0 (K - Q)
  rw [wt, wt, wt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← mul_pow, ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ s)
  nlinarith [mul_nonneg hQ hKQ]

/-- **Multiplication by a smooth function is bounded** in the Sobolev norms. -/
theorem exists_sob_mul_le (V : Test d L n) (s : ℕ) : ∃ B : ℝ≥0∞, B ≠ ∞ ∧
    ∀ ψ u : L2 d L n, (u : Config d L n → ℂ) =ᵐ[volume] (fun X => V.1 X * ψ X) →
      sob s u ≤ B * sob s ψ := by
  set a : (Fin n → Mode d) → ℝ≥0∞ := fun Q =>
    ENNReal.ofReal (2 ^ s) * wt L s Q * ‖(pwn d L n : ℂ) * G.cfL Q V‖ₑ with ha
  have hafin : ∑' Q, a Q ≠ ∞ := by
    have h1 : Summable fun Q => 2 ^ s * (1 + C.sqMom L Q) ^ s * ‖(pwn d L n : ℂ) * G.cfL Q V‖ := by
      refine ((summable_weight_cfL V s).mul_left (2 ^ s * pwn d L n)).congr fun Q => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg pwn_pos.le]
      ring
    have h2 (Q : Fin n → Mode d) : a Q =
        ENNReal.ofReal (2 ^ s * (1 + C.sqMom L Q) ^ s * ‖(pwn d L n : ℂ) * G.cfL Q V‖) := by
      have := C.sqMom_nonneg (L := L) Q
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm]
      rfl
    simp_rw [h2]
    exact h1.tsum_ofReal_ne_top
  refine ⟨2 * (∑' Q, a Q) ^ 2, ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hafin),
    fun ψ u hu => ?_⟩
  refine le_trans (tsum_le_tsum fun K => ?_)
    (tsum_conv_sq_le a fun K => wt L s K * ‖coeff ψ K‖ₑ)
  refine pow_le_pow_left ?_ 2
  have h := hasSum_coeff_mul V hu K
  calc wt L s K * ‖coeff u K‖ₑ
      ≤ wt L s K * ∑' Q, ‖(pwn d L n : ℂ) * G.cfL Q V * coeff ψ (K - Q)‖ₑ := by
        rw [← h.tsum_eq]
        gcongr
        exact eNorm_tsum_le_tsum_eNorm
    _ = ∑' Q, wt L s K * ‖(pwn d L n : ℂ) * G.cfL Q V * coeff ψ (K - Q)‖ₑ :=
        ENNReal.tsum_mul_left.symm
    _ ≤ _ := by
        refine tsum_le_tsum fun Q => ?_
        refine (mul_le_mul_left (wt_le s K Q) _).trans_eq ?_
        rw [eNorm_mul (_ * _)]
        simp only [ha]
        ring

/-- **Elliptic regularity** for eigenfunctions of `a |P|² + V`, with the dependence on the
eigenvalue. -/
theorem exists_sob_eigen_le (V : Test d L n) {a : ℝ} (ha : 0 < a) (s : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (ψ u : L2 d L n) (lam : ℝ), ‖ψ‖ = 1 →
      (u : Config d L n → ℂ) =ᵐ[volume] (fun X => V.1 X * ψ X) →
      (∀ K, (lam : ℂ) * coeff ψ K = ((a * C.sqMom L K : ℝ) : ℂ) * coeff ψ K + coeff u K) →
      sob s ψ ≤ B * ENNReal.ofReal ((1 + |lam|) ^ (2 * s)) := by
  induction s with
  | zero =>
    refine ⟨1, ENNReal.one_ne_top, fun ψ u lam h1 _ _ => ?_⟩
    rw [sob_zero, h1]
    simp
  | succ s ih =>
    obtain ⟨B, hB, h⟩ := ih
    obtain ⟨B', hB', h'⟩ := exists_sob_mul_le V s
    set α : ℝ≥0∞ := ENNReal.ofReal (1 + a⁻¹) with hα
    set γ : ℝ≥0∞ := ENNReal.ofReal a⁻¹ with hγ
    refine ⟨4 * (α ^ 2 + γ ^ 2 * B') * B, ?_, fun ψ u lam h1 hu heq => ?_⟩
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
        ⟨ENNReal.pow_ne_top ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hB'⟩)) hB
    · set l : ℝ≥0∞ := ENNReal.ofReal (1 + |lam|) with hl
      have hl1 : 1 ≤ l := ENNReal.one_le_ofReal.2 (by linarith [abs_nonneg lam])
      have hstep (K : Fin n → Mode d) : wt L (s + 1) K * ‖coeff ψ K‖ₑ ≤
          α * l * (wt L s K * ‖coeff ψ K‖ₑ) + γ * (wt L s K * ‖coeff u K‖ₑ) := by
        have hq := C.sqMom_nonneg (L := L) K
        have h2 : ((1 + C.sqMom L K : ℝ) : ℂ) * coeff ψ K =
            ((1 + lam * a⁻¹ : ℝ) : ℂ) * coeff ψ K - ((a⁻¹ : ℝ) : ℂ) * coeff u K := by
          have h3 := heq K
          have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
          have h4 : coeff u K = (lam : ℂ) * coeff ψ K - (a : ℂ) * (C.sqMom L K : ℂ) * coeff ψ K := by
            rw [h3]; push_cast; ring
          rw [h4]
          push_cast
          field_simp
          ring
        have h5 : ‖((1 + C.sqMom L K : ℝ) : ℂ) * coeff ψ K‖ₑ ≤
            α * l * ‖coeff ψ K‖ₑ + γ * ‖coeff u K‖ₑ := by
          rw [h2]
          refine (eNorm_sub_le).trans ?_
          rw [eNorm_mul, eNorm_mul]
          gcongr
          · rw [hα, hl, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, Complex.norm_real]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.norm_eq_abs]
            refine (abs_add_le _ _).trans ?_
            rw [abs_one, abs_mul, abs_of_pos (inv_pos.2 ha)]
            have := inv_pos.2 ha
            nlinarith [abs_nonneg lam]
          · rw [hγ, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have h6 : wt L (s + 1) K * ‖coeff ψ K‖ₑ =
            wt L s K * ‖((1 + C.sqMom L K : ℝ) : ℂ) * coeff ψ K‖ₑ := by
          rw [wt, wt, pow_succ, ENNReal.ofReal_mul (by positivity), eNorm_mul, mul_assoc]
          congr 2
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [h6]
        refine (mul_le_mul_right h5 _).trans_eq ?_
        ring
      calc sob (s + 1) ψ
          ≤ ∑' K, 4 * ((α * l) ^ 2 * (wt L s K * ‖coeff ψ K‖ₑ) ^ 2 +
              γ ^ 2 * (wt L s K * ‖coeff u K‖ₑ) ^ 2) := by
            refine tsum_le_tsum fun K => ?_
            refine (pow_le_pow_left (hstep K) 2).trans ((add_sq_le _ _).trans_eq ?_)
            ring
        _ = 4 * ((α * l) ^ 2 * sob s ψ + γ ^ 2 * sob s u) := by
            rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
            rfl
        _ ≤ 4 * ((α * l) ^ 2 * sob s ψ + γ ^ 2 * (l ^ 2 * (B' * sob s ψ))) := by
            gcongr
            refine (h' ψ u hu).trans ?_
            exact le_mul_of_one_le_left' (one_le_pow₀ hl1)
        _ = 4 * (α ^ 2 + γ ^ 2 * B') * l ^ 2 * sob s ψ := by ring
        _ ≤ 4 * (α ^ 2 + γ ^ 2 * B') * l ^ 2 * (B * ENNReal.ofReal ((1 + |lam|) ^ (2 * s))) := by
            gcongr
            exact h ψ u lam h1 hu heq
        _ = _ := by
            rw [mul_add 2 s 1, mul_one, pow_add, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow (by positivity) 2]
            ring

end NYMomentum.M

end
