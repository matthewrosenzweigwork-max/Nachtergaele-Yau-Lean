module

public import NYMomentum.Lib.H.Pure
public import NYMomentum.Lib.H.Cutoff

/-!
# Continuity of the tail of a pure state

At a fixed cutoff the tail of a pure state is `L^{-d} ‖T ψ‖²` for a bounded operator `T`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The tail of a pure state as the square of a bounded operator. -/
theorem exists_tailOp (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) (M : ℝ) :
    ∃ T : L2 d L n →L[ℂ] L2 d L n, ∀ (Γ : DensityMatrix d L) (ψ : sector d L n), IsPure Γ n ψ →
      Γ.tail M = ENNReal.ofReal ((L ^ d)⁻¹ * ‖T (ψ : L2 d L n)‖ ^ 2) := by
  classical
  set c : (Fin n → Mode d) → ℝ := fun K => ∑ j, if M < ‖momentum L (K j)‖ then (1 : ℝ) else 0 with hc
  have hc0 (K) : 0 ≤ c K := Finset.sum_nonneg fun _ _ => by split_ifs <;> simp
  have hcn (K) : c K ≤ n := by
    calc c K ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
      _ = n := by simp
  obtain ⟨T, hT, -⟩ := C.exists_multiplier (L := L) (fun K => ((√(c K) : ℝ) : ℂ)) (C := √n) fun K => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hcn K)
  have hL : 0 ≤ (L ^ d)⁻¹ := inv_nonneg.2 (pow_nonneg (Fact.out : 0 < L).le _)
  refine ⟨T, fun Γ ψ h => ?_⟩
  have hs := C.hasSum_norm_coeff_sq (T (ψ : L2 d L n))
  have e : Γ.tail M = ENNReal.ofReal ((L ^ d)⁻¹) *
      ∑' k : {k : Mode d // M < ‖momentum L k‖}, ENNReal.ofReal
      (⟪(lp.single 2 n ψ : Fock d L), occupation L (k : Mode d) (lp.single 2 n ψ)⟫_ℂ).re := by
    rw [DensityMatrix.tail]
    exact congrArg _ (tsum_congr fun k => by rw [N_of_isPure h])
  rw [e, ENNReal.ofReal_mul hL, tsum_tail_occupation, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  congr 1
  refine tsum_congr fun K => ?_
  rw [hT, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hc0 K), ENNReal.ofReal_mul (hc0 K), hc,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by split_ifs <;> simp]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

end NYMomentum.H

end
