module

public import NYMomentum.Lib.G.Corner
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Doubling a coordinate

If almost no configuration has both copies of a doubled coordinate in `Z`, then `Z` is null. Applied
to the two doubled coordinates of the rectangle argument.
-/

open MeasureTheory Filter Topology

public section

namespace NYMomentum.H

variable {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)]

/-- The labels with `k` replaced by the additional last one. -/
@[expose] def dbl {m : ℕ} (k : Fin (m + 1)) (j : Fin (m + 1)) : Fin (m + 2) :=
  if j = k then Fin.last (m + 1) else j.castSucc

theorem dbl_val {m : ℕ} (k j : Fin (m + 1)) :
    (dbl k j : ℕ) = if (j : ℕ) = k then m + 1 else j := by
  by_cases h : j = k
  · simp [dbl, h]
  · simp [dbl, h, Fin.val_inj]

theorem corner_val {n : ℕ} (hn : 2 ≤ n) (i j : Bool) (k : Fin n) :
    (G.corner hn i j k : ℕ) = if (k : ℕ) = 0 then (if i then n else k) else
      if (k : ℕ) = 1 then (if j then n + 1 else k) else k := by
  have h0 : k = ⟨0, by omega⟩ ↔ (k : ℕ) = 0 := Fin.ext_iff
  have h1 : k = ⟨1, by omega⟩ ↔ (k : ℕ) = 1 := Fin.ext_iff
  simp only [G.corner, h0, h1]
  split_ifs <;> simp

theorem null_of_double {m : ℕ} (k : Fin (m + 1)) {Z : Set (Fin (m + 1) → α)} (hZ : MeasurableSet Z)
    (h : ∀ᵐ Y : Fin (m + 2) → α, ¬((fun j => Y (Fin.castSucc j)) ∈ Z ∧ (fun j => Y (dbl k j)) ∈ Z)) :
    ∀ᵐ X : Fin (m + 1) → α, X ∉ Z := by
  have h1 := ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => α)
    (Fin.last (m + 1))).symm _).quasiMeasurePreserving.ae h
  have h2 : ∀ᵐ q : α × (Fin (m + 1) → α), ¬(q.2 ∈ Z ∧ Function.update q.2 k q.1 ∈ Z) := by
    filter_upwards [h1] with q hq
    have e1 : (fun j : Fin (m + 1) => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => α)
        (Fin.last (m + 1))).symm q (Fin.castSucc j)) = q.2 := by
      funext j
      change Fin.insertNth (α := fun _ => α) (Fin.last (m + 1)) q.1 q.2 (Fin.castSucc j) = q.2 j
      rw [← Fin.succAbove_last_apply, Fin.insertNth_apply_succAbove]
    have e2 : (fun j : Fin (m + 1) => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => α)
        (Fin.last (m + 1))).symm q (dbl k j)) = Function.update q.2 k q.1 := by
      funext j
      by_cases hj : j = k
      · subst hj
        change Fin.insertNth (α := fun _ => α) (Fin.last (m + 1)) q.1 q.2 (dbl j j) = _
        rw [dbl, ite_eq_left rfl, Fin.insertNth_apply_same, Function.update_self]
      · rw [Function.update_of_ne hj, ← congrFun e1 j, dbl, ite_eq_right hj]
    rwa [e1, e2] at hq
  have hm : MeasurableSet {q : (Fin (m + 1) → α) × α | ¬(q.1 ∈ Z ∧ Function.update q.1 k q.2 ∈ Z)} := by
    have hu : Measurable fun q : (Fin (m + 1) → α) × α => Function.update q.1 k q.2 := by
      refine measurable_pi_iff.2 fun j => ?_
      by_cases hj : j = k
      · subst hj; simpa using measurable_snd
      · simp only [Function.update_of_ne hj]
        exact (measurable_pi_apply j).comp measurable_fst
    exact ((measurable_fst hZ).inter (hu hZ)).compl
  have h3 : ∀ᵐ X : Fin (m + 1) → α, ∀ᵐ x' : α, ¬(X ∈ Z ∧ Function.update X k x' ∈ Z) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h2)
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => α) k
  let ins : α → (Fin m → α) → Fin (m + 1) → α := fun x W =>
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) k).symm (x, W)
  have hup : ∀ x x' W, Function.update (ins x W) k x' = ins x' W := fun x x' W => by
    change Function.update (Fin.insertNth (α := fun _ => α) k x W) k x' =
      Fin.insertNth (α := fun _ => α) k x' W
    exact Fin.update_insertNth _ _ _ _
  have h4 : ∀ᵐ W : Fin m → α, ∀ᵐ x : α, ∀ᵐ x' : α, ¬(ins x W ∈ Z ∧ ins x' W ∈ Z) := by
    have h5 := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((hp.symm _).quasiMeasurePreserving.ae h3))
    filter_upwards [h5] with W hW
    filter_upwards [hW] with x hx
    filter_upwards [hx] with x' hx'
    have h6 := hup x x' W
    change ¬(ins x W ∈ Z ∧ Function.update (ins x W) k x' ∈ Z) at hx'
    rwa [h6] at hx'
  have h7 : ∀ᵐ W : Fin m → α, ∀ᵐ x : α, ins x W ∉ Z := by
    filter_upwards [h4] with W hW
    by_cases hc : ∀ᵐ x' : α, ins x' W ∉ Z
    · exact hc
    · filter_upwards [hW] with x hx hxZ
      exact hc (hx.mono fun x' hx' h => hx' ⟨hxZ, h⟩)
  have hme : MeasurableSet {q : (Fin m → α) × α | ins q.2 q.1 ∉ Z} :=
    ((((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) k).symm.measurable).comp
      measurable_swap) hZ).compl
  have h8 : ∀ᵐ q : (Fin m → α) × α, ins q.2 q.1 ∉ Z := (Measure.ae_prod_iff_ae_ae hme).2 h7
  have h9 : ∀ᵐ q : α × (Fin m → α), ins q.1 q.2 ∉ Z :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h8
  filter_upwards [hp.quasiMeasurePreserving.ae h9] with X hX
  have e : ins (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) k X).1
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) k X).2 = X :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) k).symm_apply_apply X
  rwa [e] at hX

/-- If almost no configuration has its four corners in `Z`, then `Z` is null. -/
theorem null_of_corners {n : ℕ} (hn : 2 ≤ n) {Z : Set (Fin n → α)} (hZ : MeasurableSet Z)
    (h : ∀ᵐ Y : Fin (n + 2) → α, ¬∀ i j, Y ∘ G.corner hn i j ∈ Z) : ∀ᵐ X : Fin n → α, X ∉ Z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let k0 : Fin (m + 1) := ⟨0, by omega⟩
  let k1 : Fin (m + 1 + 1) := ⟨1, by omega⟩
  have e00 : G.corner hn false false = fun j => (Fin.castSucc (Fin.castSucc j)) := by
    funext j
    refine Fin.ext ?_
    rw [corner_val]
    simp
  have e10 : G.corner hn true false = fun j => Fin.castSucc (dbl k0 j) := by
    funext j
    refine Fin.ext ?_
    rw [corner_val, Fin.val_castSucc, dbl_val]
    by_cases h0 : (j : ℕ) = 0 <;> simp [k0, h0]
  have e01 : G.corner hn false true = fun j => dbl k1 (Fin.castSucc j) := by
    funext j
    refine Fin.ext ?_
    rw [corner_val, dbl_val, Fin.val_castSucc]
    by_cases h0 : (j : ℕ) = 0
    · simp [k1, h0]
    · by_cases h1 : (j : ℕ) = 1 <;> simp [k1, h0, h1]
  have e11 : G.corner hn true true = fun j => dbl k1 (dbl k0 j) := by
    funext j
    refine Fin.ext ?_
    rw [corner_val, dbl_val, dbl_val]
    by_cases h0 : (j : ℕ) = 0
    · have : m ≠ 0 := by omega
      simp [k0, k1, h0, this]
    · by_cases h1 : (j : ℕ) = 1 <;> simp [k0, k1, h0, h1]
  have hc (ι : Fin (m + 1) → Fin (m + 1 + 1)) :
      Measurable fun X : Fin (m + 1 + 1) → α => fun j => X (ι j) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have key := null_of_double k1 (Z := {X | (fun j => X (Fin.castSucc j)) ∈ Z ∧
    (fun j => X (dbl k0 j)) ∈ Z}) ((hc _ hZ).inter (hc _ hZ)) ?_
  · exact null_of_double k0 hZ key
  filter_upwards [h] with Y hY hY'
  refine hY ?_
  have h1 := hY'.1
  have h2 := hY'.2
  rintro (_ | _) (_ | _)
  · rw [e00]; exact h1.1
  · rw [e01]; exact h2.1
  · rw [e10]; exact h1.2
  · rw [e11]; exact h2.2

end NYMomentum.H

end
