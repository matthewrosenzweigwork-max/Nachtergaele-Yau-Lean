module

public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# Sums over unordered pairs
-/

open Finset

public section

namespace NYMomentum.J

/-- For a symmetric summand, the sum over `i < j` is half of the full sum without the diagonal. -/
theorem two_mul_sum_Ioi {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * ∑ i, ∑ j ∈ Ioi i, f i j = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  have h := sum_sum_Ioi_add_eq_sum_sum_off_diag f
  have h1 : ∑ i, ∑ j ∈ Ioi i, (f j i + f i j) = 2 * ∑ i, ∑ j ∈ Ioi i, f i j := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [hf j i]; ring
  have h2 : ∑ i, ∑ j ∈ {i}ᶜ, f j i = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [eq_sub_iff_add_eq, add_comm]
    simp_rw [hf i]
    rw [Fintype.sum_eq_add_sum_compl i (fun j => f j i)]
  rw [← h1, h, h2]

end NYMomentum.J

end
