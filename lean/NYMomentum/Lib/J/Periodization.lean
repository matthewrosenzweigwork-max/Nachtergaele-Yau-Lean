module

public import NYMomentum.Defs.InteractionPeriodic
public import NYMomentum.Defs.Rep

/-!
# Translates of a short range interaction

If `2 R < L`, a point of the centred cube translated by a nonzero lattice vector `L k` is outside
the range of `W`; hence `W_L` agrees with `W` on the centred fundamental cube.
-/

open MeasureTheory Filter Topology

public section

namespace NYMomentum.J

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- A nonzero lattice translate of a point with coordinates of size at most `L / 2` is out of
range. -/
theorem translate_eq_zero (W : Interaction d R) (hL : 2 * R < L) {y : Space d}
    (hy : ∀ i, |y i| ≤ L / 2) {k : Mode d} (hk : k ≠ 0) :
    W.toFun (y + WithLp.toLp 2 fun i => L * (k i : ℝ)) = 0 := by
  have hL0 : 0 < L := Fact.out
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have h1 := W.support' h
  rw [mem_closedBall_zero_iff] at h1
  have h2 := (PiLp.norm_apply_le (y + WithLp.toLp 2 fun i => L * (k i : ℝ)) i).trans h1
  have h3 : (1 : ℝ) ≤ |(k i : ℝ)| := by
    have h : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
    exact_mod_cast h
  have h4 : L ≤ |L * (k i : ℝ)| := by
    rw [abs_mul, abs_of_pos hL0]
    exact le_mul_of_one_le_right hL0.le h3
  have h5 : |L * (k i : ℝ)| - |y i| ≤ |y i + L * (k i : ℝ)| := by
    have h := abs_sub_abs_le_abs_add (L * (k i : ℝ)) (y i)
    rwa [add_comm (L * (k i : ℝ))] at h
  rw [PiLp.add_apply, Real.norm_eq_abs] at h2
  change |y i + L * (k i : ℝ)| ≤ R at h2
  linarith [hy i]

/-- The coordinates of the representative have size at most `L / 2`. -/
theorem abs_rep_apply_le (x : Torus d L) (i : Fin d) : |rep x i| ≤ L / 2 := by
  have h := (AddCircle.equivIco L (-(L / 2)) (x i)).2
  change |((AddCircle.equivIco L (-(L / 2)) (x i) : ℝ))| ≤ L / 2
  rw [abs_le]
  exact ⟨h.1, by linarith [h.2]⟩

/-- `W_L` agrees with `W` on the centred fundamental cube. -/
theorem periodic_eq_rep (W : Interaction d R) (hL : 2 * R < L) (x : Torus d L) :
    W.periodic L x = W.toFun (rep x) := by
  rw [Interaction.periodic, tsum_eq_single (0 : Mode d)]
  · congr 1
    ext i
    simp
  · exact fun k hk => translate_eq_zero W hL (abs_rep_apply_le x) hk

end NYMomentum.J

end
