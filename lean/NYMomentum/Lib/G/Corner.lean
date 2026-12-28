module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic

/-!
# The four corners of the rectangle argument (tex 721-740)

Two extra particles carry the second copies `x₁, y₁` of the first two positions. In the mixed
difference over the four corners `(xᵢ, yⱼ)` only the interaction of the first two particles survives.
-/

public section

namespace NYMomentum.G

variable {n : ℕ}

/-- The labels of the four corners: `corner hn i j` selects `(xᵢ, yⱼ, Z)`. -/
@[expose] def corner (hn : 2 ≤ n) (i j : Bool) (k : Fin n) : Fin (n + 2) :=
  if k = ⟨0, by omega⟩ then (if i then Fin.natAdd n 0 else k.castAdd 2)
  else if k = ⟨1, by omega⟩ then (if j then Fin.natAdd n 1 else k.castAdd 2)
  else k.castAdd 2

theorem corner_injective (hn : 2 ≤ n) (i j : Bool) : Function.Injective (corner hn i j) := by
  intro k l h
  unfold corner at h
  split_ifs at h <;> simp_all [Fin.ext_iff] <;> omega

/-- The label of `xᵢ`. -/
@[expose] def cx (hn : 2 ≤ n) (i : Bool) : Fin (n + 2) := corner hn i false ⟨0, by omega⟩

/-- The label of `yⱼ`. -/
@[expose] def cy (hn : 2 ≤ n) (j : Bool) : Fin (n + 2) := corner hn false j ⟨1, by omega⟩

theorem corner_zero (hn : 2 ≤ n) (i j : Bool) : corner hn i j ⟨0, by omega⟩ = cx hn i := by
  simp [cx, corner]

theorem corner_one (hn : 2 ≤ n) (i j : Bool) : corner hn i j ⟨1, by omega⟩ = cy hn j := by
  simp [cy, corner]

theorem corner_of_ne_zero (hn : 2 ≤ n) (i i' j : Bool) {k : Fin n} (hk : k ≠ ⟨0, by omega⟩) :
    corner hn i j k = corner hn i' j k := by
  simp [corner, hk]

theorem corner_of_ne_one (hn : 2 ≤ n) (i j j' : Bool) {k : Fin n} (hk : k ≠ ⟨1, by omega⟩) :
    corner hn i j k = corner hn i j' k := by
  simp [corner, hk]

/-- The mixed difference over the four corners. -/
@[expose] def mixed {E : Type*} [AddCommGroup E] (f : Bool → Bool → E) : E :=
  f false false - f false true - f true false + f true true

/-- One-body terms disappear in the mixed difference. -/
theorem mixed_one {E : Type*} [AddCommGroup E] (hn : 2 ≤ n) (T : Fin (n + 2) → E) :
    mixed (fun i j => ∑ k, T (corner hn i j k)) = 0 := by
  simp only [mixed]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h0 : k = ⟨0, by omega⟩
  · have h1 : k ≠ ⟨1, by omega⟩ := by rw [h0]; simp [Fin.ext_iff]
    rw [corner_of_ne_one hn false true false h1, corner_of_ne_one hn true true false h1]
    abel
  · rw [corner_of_ne_zero hn true false false h0, corner_of_ne_zero hn true false true h0]
    abel

/-- Only the interaction of the first two particles survives in the mixed difference. -/
theorem mixed_two {E : Type*} [AddCommGroup E] (hn : 2 ≤ n) (u : Fin (n + 2) → Fin (n + 2) → E) :
    mixed (fun i j => ∑ k, ∑ l ∈ Finset.Ioi k, u (corner hn i j k) (corner hn i j l)) =
      mixed fun i j => u (cx hn i) (cy hn j) := by
  have key : ∀ k l : Fin n, k < l → ¬(k = ⟨0, by omega⟩ ∧ l = ⟨1, by omega⟩) →
      mixed (fun i j => u (corner hn i j k) (corner hn i j l)) = 0 := by
    intro k l hkl h
    simp only [mixed]
    by_cases h0 : k = ⟨0, by omega⟩
    · have h1 : k ≠ ⟨1, by omega⟩ := by rw [h0]; simp [Fin.ext_iff]
      have h2 : l ≠ ⟨1, by omega⟩ := fun h' => h ⟨h0, h'⟩
      rw [corner_of_ne_one hn false true false h1, corner_of_ne_one hn true true false h1,
        corner_of_ne_one hn false true false h2, corner_of_ne_one hn true true false h2]
      abel
    · have h2 : l ≠ ⟨0, by omega⟩ := by
        intro h'
        rw [h', Fin.lt_def] at hkl
        exact absurd hkl (Nat.not_lt_zero _)
      rw [corner_of_ne_zero hn true false false h0, corner_of_ne_zero hn true false true h0,
        corner_of_ne_zero hn true false false h2, corner_of_ne_zero hn true false true h2]
      abel
  have h1 : mixed (fun i j => ∑ k, ∑ l ∈ Finset.Ioi k, u (corner hn i j k) (corner hn i j l)) =
      ∑ k, ∑ l ∈ Finset.Ioi k, mixed fun i j => u (corner hn i j k) (corner hn i j l) := by
    simp only [mixed, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, Finset.sum_eq_single ⟨0, by omega⟩, Finset.sum_eq_single ⟨1, by omega⟩]
  · simp only [corner_zero, corner_one]
  · intro l hl h
    exact key _ _ (Finset.mem_Ioi.1 hl) fun h' => h h'.2
  · intro h
    exact absurd (Finset.mem_Ioi.2 (by simp [Fin.lt_def])) h
  · intro k _ h
    exact Finset.sum_eq_zero fun l hl => key _ _ (Finset.mem_Ioi.1 hl) fun h' => h h'.1
  · simp

end NYMomentum.G

end
