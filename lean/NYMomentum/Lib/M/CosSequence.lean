module

public import NYMomentum.Defs.ExpNormSq
public import NYMomentum.Lib.J.Recurrence
public import NYMomentum.Lib.M.CosPotential

/-!
# The coefficients of an odd eigenfunction for the cosine potential (2708-2732)

The coefficients satisfy the recurrence; the growth of `j!` gives the finite exponential moments and the
infinite Gaussian moments.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {L : ℝ} [Fact (0 < L)] {v E : ℝ}

theorem coeff_diag_neg {ψ : L2 1 L 2} (hψ : ψ ∈ sector 1 L 2) (j : ℤ) :
    coeff ψ (diag (-j)) = -coeff ψ (diag j) := by
  rw [← diag_swap, (mem_sector_two ψ).1 hψ]

/-- Sums over the momenta of a function of total momentum zero. -/
theorem tsum_diag {ψ : L2 1 L 2} (h0 : ∀ K : Fin 2 → Mode 1, K 0 + K 1 ≠ 0 → coeff ψ K = 0)
    (w : (Fin 2 → Mode 1) → ℝ) :
    ∑' K, ENNReal.ofReal (w K * ‖coeff ψ K‖ ^ 2) =
      ∑' j : ℤ, ENNReal.ofReal (w (diag j) * ‖coeff ψ (diag j)‖ ^ 2) := by
  refine (diag_injective.tsum_eq fun K hK => ?_).symm
  by_contra hr
  refine hK ?_
  have h1 : K 0 + K 1 ≠ 0 := fun h => hr ⟨K 0 0, (eq_diag h).symm⟩
  simp only [h0 K h1, norm_zero]
  simp

/-- **Recurrence and growth of the coefficients.** -/
theorem cos_sequence (hv : v ≠ 0) {ψ : L2 1 L 2} (hs : ψ ∈ sector 1 L 2)
    (h0 : ∀ K : Fin 2 → Mode 1, K 0 + K 1 ≠ 0 → coeff ψ K = 0) (hne : ψ ≠ 0)
    (hE : IsCosEigen v E ψ) :
    (∀ c : ℕ → ℂ, (∀ j : ℕ, c j = coeff ψ (diag j)) →
      c 0 = 0 ∧ c ≠ 0 ∧ (Summable fun j => ‖c j‖ ^ 2) ∧
      ∀ j : ℕ, 1 ≤ j → (((2 * Real.pi / L) ^ 2 * (j : ℝ) ^ 2 - E : ℝ) : ℂ) * c j =
        -(v / 2 : ℝ) * (c (j - 1) + c (j + 1))) ∧
    (∀ a > 0, expNormSq a ψ < ∞) ∧
    ∀ b > 0, ∑' K : Fin 2 → Mode 1, ENNReal.ofReal ((∑ j, Real.exp (b * ‖momentum L (K j)‖ ^ 2)) *
      ‖coeff ψ K‖ ^ 2) = ∞ := by
  have hL : (0 : ℝ) < L := Fact.out
  have hk : 0 < 2 * Real.pi / L := by positivity
  have key : ∀ c : ℕ → ℂ, (∀ j : ℕ, c j = coeff ψ (diag j)) →
      c 0 = 0 ∧ c ≠ 0 ∧ (Summable fun j => ‖c j‖ ^ 2) ∧
      ∀ j : ℕ, 1 ≤ j → (((2 * Real.pi / L) ^ 2 * (j : ℝ) ^ 2 - E : ℝ) : ℂ) * c j =
        -(v / 2 : ℝ) * (c (j - 1) + c (j + 1)) := by
    intro c hc
    have hc0 : c 0 = 0 := by
      have h1 := coeff_diag_neg hs 0
      rw [neg_zero, self_eq_neg] at h1
      rw [hc 0, Nat.cast_zero, h1]
    refine ⟨hc0, fun h => hne (C.ext_coeff fun K => ?_), ?_, fun j hj => ?_⟩
    · rw [C.coeff_zero]
      by_cases hK : K 0 + K 1 = 0
      · rw [eq_diag hK]
        have h1 (n : ℕ) : coeff ψ (diag n) = 0 := by rw [← hc n, h, Pi.zero_apply]
        obtain ⟨n, hn | hn⟩ := (K 0 0).eq_nat_or_neg
        · rw [hn, h1]
        · rw [hn, coeff_diag_neg hs, h1, neg_zero]
      · exact h0 K hK
    · simp only [hc]
      exact (C.hasSum_norm_coeff_sq ψ).summable.comp_injective
        (diag_injective.comp Nat.cast_injective)
    · have h1 := (isCosEigen_iff v E ψ).1 hE (diag j)
      have h2 : ∑ i, ‖momentum L (diag j i)‖ ^ 2 / 2 = (2 * Real.pi / L) ^ 2 * (j : ℝ) ^ 2 := by
        simp only [norm_momentum_diag, Fin.sum_univ_two, mul_pow, sq_abs, Int.cast_natCast]
        ring
      have h3 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
      rw [h2, coeff_cos, diag_add, diag_sub, ← h3, ← Nat.cast_succ, ← hc, ← hc, ← hc] at h1
      rw [Complex.ofReal_sub, sub_mul]
      linear_combination h1
  obtain ⟨hc0, hc1, hc2, hc3⟩ := key (fun j => coeff ψ (diag j)) fun _ => rfl
  obtain ⟨-, hexp, hgauss⟩ := J.ex_cos hL hv _ hc1 hc2 hc3
  refine ⟨key, fun a ha => ?_, fun b hb => ?_⟩
  · unfold expNormSq
    rw [tsum_diag h0 fun K => ∑ j, Real.exp (a * ‖momentum L (K j)‖)]
    refine Summable.tsum_ofReal_lt_top ?_
    have h1 := (hexp (a * (2 * Real.pi / L)) (by positivity)).mul_left 2
    have h2 (j : ℤ) : (∑ i, Real.exp (a * ‖momentum L (diag j i)‖)) =
        2 * Real.exp (a * (2 * Real.pi / L) * |(j : ℝ)|) := by
      simp only [norm_momentum_diag, Fin.sum_univ_two, mul_assoc]
      ring
    refine Summable.of_nat_of_neg ?_ ?_
    · refine h1.congr fun j => ?_
      rw [h2, Int.cast_natCast, Nat.abs_cast]
      ring
    · refine h1.congr fun j => ?_
      rw [h2, coeff_diag_neg hs, norm_neg, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]
      ring
  · rw [tsum_diag h0 fun K => ∑ j, Real.exp (b * ‖momentum L (K j)‖ ^ 2)]
    by_contra hfin
    have h1 := tsum_comp_le_tsum_of_injective (Nat.cast_injective (R := ℤ)) fun j : ℤ =>
      ENNReal.ofReal ((∑ i, Real.exp (b * ‖momentum L (diag j i)‖ ^ 2)) * ‖coeff ψ (diag j)‖ ^ 2)
    have h2 := ENNReal.summable_toReal (ne_top_of_le_ne_top hfin h1)
    refine hgauss (b * (2 * Real.pi / L) ^ 2) (by positivity) ((h2.mul_left (1 / 2)).congr fun j => ?_)
    rw [ENNReal.toReal_ofReal (by positivity)]
    simp only [norm_momentum_diag, Fin.sum_univ_two, mul_pow, sq_abs, Int.cast_natCast, mul_assoc]
    ring

end NYMomentum.M

end
