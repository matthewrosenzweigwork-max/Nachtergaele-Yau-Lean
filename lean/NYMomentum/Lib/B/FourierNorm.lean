module

public import NYMomentum.Lib.B.OccupationFourier
public import NYMomentum.Defs.ExpNormSq

/-!
# The weighted Fourier norm as a sum of occupation numbers

`∑_p e^{a|p|} ⟪ψ, n_p ψ⟫ = ‖ψ‖²_{a,n}` by Parseval's identity and an exchange of sums.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- `⟪ψ, n_p ψ⟫` as a sum over the Fourier modes. -/
theorem hasSum_inner_occupation (k : Mode d) (ψ : sector d L n) :
    HasSum (fun K : Fin n → Mode d => (((Finset.univ.filter fun j => K j = k).card : ℕ) : ℝ) *
        ‖coeff (ψ : L2 d L n) K‖ ^ 2)
      (⟪(lp.single 2 n ψ : Fock d L), occupation L k (lp.single 2 n ψ)⟫_ℂ).re := by
  rw [inner_single, Submodule.coe_inner]
  have h := (A.planeBasis d L n).hasSum_inner_mul_inner (ψ : L2 d L n)
    ((occupation L k (lp.single 2 n ψ : Fock d L)) n : L2 d L n)
  refine (Complex.hasSum_re h).congr_fun fun K => ?_
  rw [← A.coeff_eq_inner, coeff_occupation, lp.single_apply_self, ← inner_conj_symm,
    ← A.coeff_eq_inner]
  have h1 : conj (coeff (ψ : L2 d L n) K) * coeff (ψ : L2 d L n) K =
      ((‖coeff (ψ : L2 d L n) K‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_left_comm, h1, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Summing a weight over the modes, counted with multiplicity. -/
theorem tsum_card_mul (w : Mode d → ℝ≥0∞) (K : Fin n → Mode d) :
    ∑' k, w k * (((Finset.univ.filter fun j => K j = k).card : ℕ) : ℝ≥0∞) = ∑ j, w (K j) := by
  have h (k : Mode d) : w k * (((Finset.univ.filter fun j => K j = k).card : ℕ) : ℝ≥0∞) =
      ∑ j, if k = K j then w k else 0 := by
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : K j = k
    · simp [hj]
    · simp [hj, Ne.symm hj]
  rw [tsum_congr h, Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  simp

/-- (e:fourier): `∑_p e^{a|p|} ⟪ψ, n_p ψ⟫ = ‖ψ‖²_{a,n}`. -/
theorem tsum_exp_inner_occupation (a : ℝ) (ψ : sector d L n) :
    ∑' k : Mode d, ENNReal.ofReal (Real.exp (a * ‖momentum L k‖) *
      (⟪(lp.single 2 n ψ : Fock d L), occupation L k (lp.single 2 n ψ)⟫_ℂ).re) =
      expNormSq a (ψ : L2 d L n) := by
  have h (k : Mode d) : ENNReal.ofReal (Real.exp (a * ‖momentum L k‖) *
      (⟪(lp.single 2 n ψ : Fock d L), occupation L k (lp.single 2 n ψ)⟫_ℂ).re) =
      ∑' K : Fin n → Mode d, ENNReal.ofReal (Real.exp (a * ‖momentum L k‖)) *
        (((Finset.univ.filter fun j => K j = k).card : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (‖coeff (ψ : L2 d L n) K‖ ^ 2) := by
    have hs := hasSum_inner_occupation k ψ
    rw [← hs.tsum_eq, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun K => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc]
  rw [tsum_congr h, _root_.tsum_comm, expNormSq]
  refine tsum_congr fun K => ?_
  rw [ENNReal.tsum_mul_right, tsum_card_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]

end NYMomentum.B

end
