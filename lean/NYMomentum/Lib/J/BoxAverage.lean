module

public import NYMomentum.Defs.Mode
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Averages over large lattice cubes

`m^{-d} ∑_{a, b ∈ [0, m)^d} g (a - b) → ∑_k g k` for a finitely supported `g`.
-/

open Finset Filter
open scoped Topology

public section

namespace NYMomentum.J

variable {d : ℕ}

/-- The cube `[0, m)^d` in `ℤ^d`. -/
@[expose] def cube (d m : ℕ) : Finset (Mode d) := Fintype.piFinset fun _ => Ico (0 : ℤ) m

/-- The cube has `m^d` points. -/
theorem card_cube (d m : ℕ) : (cube d m).card = m ^ d := by
  simp [cube, Fintype.card_piFinset]

/-- The number of points of the cube which stay in the cube after a translation by `k`. -/
theorem card_filter_cube (k : Mode d) (m : ℕ) :
    ((cube d m).filter fun b => k + b ∈ cube d m).card = ∏ i, ((m : ℤ) - |k i|).toNat := by
  have h : ((cube d m).filter fun b => k + b ∈ cube d m) =
      Fintype.piFinset fun i => (Ico (0 : ℤ) m).filter fun t => k i + t ∈ Ico (0 : ℤ) m := by
    ext b
    simp only [cube, mem_filter, Fintype.mem_piFinset, Pi.add_apply]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [h, Fintype.card_piFinset]
  refine prod_congr rfl fun i _ => ?_
  have h2 : ((Ico (0 : ℤ) m).filter fun t => k i + t ∈ Ico (0 : ℤ) m) =
      Ico (max 0 (-k i)) (min (m : ℤ) (m - k i)) := by
    ext t
    simp only [mem_filter, mem_Ico]
    omega
  rw [h2, Int.card_Ico]
  congr 1
  rcases abs_cases (k i) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega

/-- The proportion of points which stay in the cube tends to one. -/
theorem tendsto_card_filter_cube (k : Mode d) :
    Tendsto (fun m : ℕ => (((cube d m).filter fun b => k + b ∈ cube d m).card : ℝ) / (m : ℝ) ^ d)
      atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => ∏ i : Fin d, (1 - (|k i| : ℝ) / m)) atTop (𝓝 (∏ _i : Fin d, 1)) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (|k i| : ℝ))
  rw [prod_const_one] at h
  refine h.congr' ?_
  have hb : ∀ᶠ m : ℕ in atTop, ∀ i, |k i| ≤ (m : ℤ) := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [eventually_ge_atTop (|k i|).toNat] with m hm
    omega
  filter_upwards [hb, eventually_gt_atTop 0] with m hm hm0
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [card_filter_cube, Nat.cast_prod]
  have h1 : (m : ℝ) ^ d = ∏ _i : Fin d, (m : ℝ) := by simp
  rw [h1, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h2 : ((((m : ℤ) - |k i|).toNat : ℕ) : ℝ) = (m : ℝ) - |(k i : ℝ)| := by
    have h3 : ((((m : ℤ) - |k i|).toNat : ℕ) : ℤ) = (m : ℤ) - |k i| :=
      Int.toNat_of_nonneg (by have := hm i; omega)
    have h4 := congrArg (fun z : ℤ => (z : ℝ)) h3
    rw [Int.cast_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_abs] at h4
    exact h4
  rw [h2]
  field_simp

/-- Double sum over the cube of a finitely supported function of the difference. -/
theorem sum_cube_sub (g : Mode d → ℝ) {s : Finset (Mode d)} (hg : ∀ k ∉ s, g k = 0) (m : ℕ) :
    ∑ a ∈ cube d m, ∑ b ∈ cube d m, g (a - b) =
      ∑ k ∈ s, ((cube d m).filter fun b => k + b ∈ cube d m).card * g k := by
  have h1 : ∀ b : Mode d, ∑ a ∈ cube d m, g (a - b) =
      ∑ k ∈ s, if k + b ∈ cube d m then g k else 0 := by
    intro b
    have h2 : ∀ a : Mode d, g (a - b) = ∑ k ∈ s, if a = k + b then g k else 0 := by
      intro a
      simp_rw [← sub_eq_iff_eq_add]
      rw [sum_ite_eq]
      split
      · rfl
      · next h => exact hg _ h
    simp_rw [h2]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_ite_eq' _ _ _
  rw [sum_comm]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- `m^{-d} ∑_{a, b} g (a - b) → ∑_k g k`. -/
theorem tendsto_sum_cube_sub (g : Mode d → ℝ) {s : Finset (Mode d)} (hg : ∀ k ∉ s, g k = 0) :
    Tendsto (fun m : ℕ => (∑ a ∈ cube d m, ∑ b ∈ cube d m, g (a - b)) / (m : ℝ) ^ d) atTop
      (𝓝 (∑' k, g k)) := by
  rw [tsum_eq_sum hg]
  have h : Tendsto (fun m : ℕ => ∑ k ∈ s,
      ((((cube d m).filter fun b => k + b ∈ cube d m).card : ℝ) / (m : ℝ) ^ d) * g k) atTop
      (𝓝 (∑ k ∈ s, 1 * g k)) :=
    tendsto_finsetSum _ fun k _ => (tendsto_card_filter_cube k).mul_const _
  simp only [one_mul] at h
  refine h.congr fun m => ?_
  rw [sum_cube_sub g hg, sum_div]
  exact sum_congr rfl fun k _ => by ring

end NYMomentum.J

end
