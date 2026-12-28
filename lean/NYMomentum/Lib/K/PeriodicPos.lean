module

public import NYMomentum.Lib.J.Stable

/-!
# Weighted positivity on the torus

(2140-2144): if the weighted double sums of an interaction are nonnegative in `ℝ^d`, then so are
those of the periodized interaction, by repeating the configuration in `m^d` adjacent cubes. The
diagonal is included, so no lower bound on `L` is needed.
-/

open MeasureTheory Filter Topology Finset

public section

namespace NYMomentum.K

open J

variable {d : ℕ} {R : ℝ} {L : ℝ} {n : ℕ}

/-- The weighted double sum of the replicated configuration. -/
theorem replicated_nonneg (W : Interaction d R)
    (hW : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → Space d), (∀ i, 0 ≤ s i) →
      0 ≤ ∑ i, ∑ j, s i * s j * W.toFun (x i - x j))
    (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (x : Fin n → Space d) (m : ℕ) :
    0 ≤ ∑ i, ∑ j, s i * s j *
      ∑ a ∈ cube d m, ∑ b ∈ cube d m, W.toFun (x i - x j + lat L (a - b)) := by
  classical
  let y : Fin n × (cube d m) → Space d := fun p => x p.1 + lat L p.2
  let e : Fin (Fintype.card (Fin n × (cube d m))) ≃ Fin n × (cube d m) :=
    (Fintype.equivFin _).symm
  have h := hW _ (fun i => s (e i).1) (fun i => y (e i)) fun i => hs _
  have h3 : ∑ i, ∑ j, s (e i).1 * s (e j).1 * W.toFun (y (e i) - y (e j)) =
      ∑ p, ∑ q, s p.1 * s q.1 * W.toFun (y p - y q) := by
    rw [← Equiv.sum_comp e (fun p => ∑ q, s p.1 * s q.1 * W.toFun (y p - y q))]
    exact sum_congr rfl fun i _ =>
      Equiv.sum_comp e (fun q => s (e i).1 * s q.1 * W.toFun (y (e i) - y q))
  rw [h3, Fintype.sum_prod_type] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, ← sum_coe_sort (cube d m)]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, ← sum_coe_sort (cube d m)]
  refine sum_congr rfl fun b _ => ?_
  congr 2
  simp only [y, lat_sub]
  abel

variable [Fact (0 < L)]

/-- (2140-2144): **weighted positivity of the periodized interaction**. -/
theorem periodic_nonneg (W : Interaction d R)
    (hW : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → Space d), (∀ i, 0 ≤ s i) →
      0 ≤ ∑ i, ∑ j, s i * s j * W.toFun (x i - x j))
    (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (X : Config d L n) :
    0 ≤ ∑ i, ∑ j, s i * s j * W.periodic L (X i - X j) := by
  set x : Fin n → Space d := fun i => rep (X i) with hx
  have hlim : ∀ i j, Tendsto (fun m : ℕ => (∑ a ∈ cube d m, ∑ b ∈ cube d m,
      W.toFun (x i - x j + lat L (a - b))) / (m : ℝ) ^ d) atTop
      (𝓝 (W.periodic L (X i - X j))) := by
    intro i j
    obtain ⟨s, hs⟩ := A.exists_finset_eventually_translate_eq_zero (L := L) W
      (fun l => x i l - x j l)
    have hs0 := hs.self_of_nhds
    have h := tendsto_sum_cube_sub (fun k => W.toFun (x i - x j + lat L k)) (s := s)
      fun k hk => hs0 k hk
    have hc : (fun l => ((x i l - x j l : ℝ) : AddCircle L)) = X i - X j := by
      funext l
      have h1 : ∀ i, ((x i l : ℝ) : AddCircle L) = X i l := fun i => AddCircle.coe_equivIco
      rw [AddCircle.coe_sub, h1, h1]
      rfl
    rw [← hc, A.periodic_coe]
    exact h
  have hsum : Tendsto (fun m : ℕ => ∑ i, ∑ j, s i * s j *
      ((∑ a ∈ cube d m, ∑ b ∈ cube d m, W.toFun (x i - x j + lat L (a - b))) / (m : ℝ) ^ d)) atTop
      (𝓝 (∑ i, ∑ j, s i * s j * W.periodic L (X i - X j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hlim i j).const_mul _
  refine ge_of_tendsto' hsum fun m => ?_
  have h := div_nonneg (replicated_nonneg (L := L) W hW s hs x m) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ d)
  simpa only [sum_div, mul_div_assoc] using h

end NYMomentum.K

end
