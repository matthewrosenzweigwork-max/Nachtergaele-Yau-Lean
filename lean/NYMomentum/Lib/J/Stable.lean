module

public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Decomposition
public import NYMomentum.Defs.PairPotential
public import NYMomentum.Lib.A.Periodic
public import NYMomentum.Lib.J.BoxAverage
public import NYMomentum.Lib.J.Pairs
public import NYMomentum.Lib.J.Periodization

/-!
# Stability of the interaction, in space and on the torus

(1930-1932): a decomposable interaction is stable. (1934-1943): stability in `ℝ^d` passes to the
periodized interaction, by repeating the configuration in `m^d` adjacent cubes.
-/

open MeasureTheory Filter Topology Finset

public section

namespace NYMomentum.J

variable {d : ℕ} {R : ℝ}

/-- (1930-1932): stability with `B = W₁(0)/2`. -/
theorem stable_of_decomposition (W : Interaction d R) (D : Decomposition W) (n : ℕ)
    (x : Fin n → Space d) :
    -(D.W₁ 0 / 2) * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j) := by
  have hp := D.posDef n x
  have hsym : ∀ i j, D.W₁ (x i - x j) = D.W₁ (x j - x i) := fun i j => by
    simpa using hp.isHermitian.apply j i
  have h0 : 0 ≤ ∑ i, ∑ j, D.W₁ (x i - x j) := by
    have := hp.dotProduct_mulVec_nonneg (fun _ => 1)
    simpa [dotProduct, Matrix.mulVec] using this
  have h2 := two_mul_sum_Ioi (fun i j => D.W₁ (x i - x j)) hsym
  have h3 : ∑ i : Fin n, D.W₁ (x i - x i) = n * D.W₁ 0 := by simp
  rw [h3] at h2
  have h4 : ∑ i, ∑ j ∈ Ioi i, D.W₁ (x i - x j) ≤ ∑ i, ∑ j ∈ Ioi i, W.toFun (x i - x j) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [D.sum_eq]
    exact le_add_of_nonneg_left (D.nonneg _)
  linarith

variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The lattice vector `L k`. -/
@[expose] noncomputable def lat (L : ℝ) (k : Mode d) : Space d := WithLp.toLp 2 fun i => L * (k i : ℝ)

/-- `lat` is additive. -/
theorem lat_sub (L : ℝ) (a b : Mode d) : lat L (a - b) = lat L a - lat L b := by
  ext i
  simp [lat, mul_sub]

/-- The energy of the replicated configuration, without the diagonal. -/
theorem replicated_bound (W : Interaction d R) (hL : 2 * R < L) {B : ℝ}
    (hB : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) (hn : 2 ≤ n) (x : Fin n → Space d)
    {m : ℕ} (hm : 1 ≤ m) :
    -(2 * B * n) * (m : ℝ) ^ d ≤ ∑ i, ∑ j ∈ univ.erase i,
      ∑ a ∈ cube d m, ∑ b ∈ cube d m, W.toFun (x i - x j + lat L (a - b)) := by
  classical
  let y : Fin n × (cube d m) → Space d := fun p => x p.1 + lat L p.2
  have hcard : Fintype.card (Fin n × (cube d m)) = n * m ^ d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, card_cube]
  let e : Fin (n * m ^ d) ≃ Fin n × (cube d m) := (Fintype.equivFinOfCardEq hcard).symm
  have hN : 2 ≤ n * m ^ d := hn.trans (Nat.le_mul_of_pos_right n (pow_pos hm d))
  have h := hB _ hN (fun i => y (e i))
  have h2 := two_mul_sum_Ioi (fun i j => W.toFun (y (e i) - y (e j))) fun i j => by
    rw [← W.even', neg_sub]
  have h3 : ∑ i, ∑ j, W.toFun (y (e i) - y (e j)) = ∑ p, ∑ q, W.toFun (y p - y q) := by
    rw [← Equiv.sum_comp e (fun p => ∑ q, W.toFun (y p - y q))]
    exact sum_congr rfl fun i _ => Equiv.sum_comp e (fun q => W.toFun (y (e i) - y q))
  have h4 : ∑ p, ∑ q, W.toFun (y p - y q) = ∑ i, ∑ j,
      ∑ a ∈ cube d m, ∑ b ∈ cube d m, W.toFun (x i - x j + lat L (a - b)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_coe_sort (cube d m)]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_coe_sort (cube d m)]
    refine sum_congr rfl fun b _ => congrArg W.toFun ?_
    simp only [y, lat_sub]
    abel
  have h5 : ∀ i : Fin n, ∑ a ∈ cube d m, ∑ b ∈ cube d m, W.toFun (x i - x i + lat L (a - b)) =
      (m : ℝ) ^ d * W.toFun 0 := by
    intro i
    have h6 : ∀ a ∈ cube d m, ∑ b ∈ cube d m, W.toFun (x i - x i + lat L (a - b)) =
        W.toFun 0 := by
      intro a ha
      rw [sum_eq_single_of_mem a ha]
      · congr 1
        ext l
        simp [lat]
      · intro b _ hb
        rw [sub_self]
        exact translate_eq_zero W hL (y := 0)
          (fun _ => by simpa using (div_pos (Fact.out : 0 < L) two_pos).le)
          (sub_ne_zero.2 (Ne.symm hb))
    rw [sum_congr rfl h6, sum_const, card_cube, nsmul_eq_mul, Nat.cast_pow]
  have h7 : ∑ i, W.toFun (y (e i) - y (e i)) = (n : ℝ) * ((m : ℝ) ^ d * W.toFun 0) := by
    simp only [sub_self, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow]
    ring
  have h8 : ∑ i, ∑ j, ∑ a ∈ cube d m, ∑ b ∈ cube d m, W.toFun (x i - x j + lat L (a - b)) =
      (∑ i, ∑ j ∈ univ.erase i,
        ∑ a ∈ cube d m, ∑ b ∈ cube d m, W.toFun (x i - x j + lat L (a - b))) +
      (n : ℝ) * ((m : ℝ) ^ d * W.toFun 0) := by
    have h9 : (n : ℝ) * ((m : ℝ) ^ d * W.toFun 0) = ∑ _i : Fin n, (m : ℝ) ^ d * W.toFun 0 := by
      simp
    rw [h9, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← h5 i]
    exact (sum_erase_add univ _ (mem_univ i)).symm
  rw [h3, h4, h7, h8] at h2
  push_cast at h
  linarith

/-- (1934-1943): stability in `ℝ^d` implies stability on the torus, with the same constant. -/
theorem stable_periodic (W : Interaction d R) (hL : 2 * R < L) {B : ℝ}
    (hB : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) (hn : 2 ≤ n) (X : Config d L n) :
    -B * n ≤ pairPotential W X := by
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
  have hsum : Tendsto (fun m : ℕ => ∑ i, ∑ j ∈ univ.erase i,
      (∑ a ∈ cube d m, ∑ b ∈ cube d m, W.toFun (x i - x j + lat L (a - b))) / (m : ℝ) ^ d) atTop
      (𝓝 (∑ i, ∑ j ∈ univ.erase i, W.periodic L (X i - X j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hlim i j
  have hge : -(2 * B * n) ≤ ∑ i, ∑ j ∈ univ.erase i, W.periodic L (X i - X j) := by
    refine ge_of_tendsto hsum ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0 : ℝ) < (m : ℝ) ^ d := by positivity
    have h := replicated_bound W hL hB hn x hm
    rw [← le_div_iff₀ hm'] at h
    simpa only [sum_div] using h
  have h2 := two_mul_sum_Ioi (fun i j => W.periodic L (X i - X j)) fun i j => by
    rw [← A.periodic_neg, neg_sub]
  have h3 : ∑ i, ∑ j ∈ univ.erase i, W.periodic L (X i - X j) =
      (∑ i, ∑ j, W.periodic L (X i - X j)) - ∑ i, W.periodic L (X i - X i) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_erase_eq_sub (mem_univ i)
  rw [pairPotential]
  linarith

end NYMomentum.J

end
