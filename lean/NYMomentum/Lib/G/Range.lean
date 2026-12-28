module

public import NYMomentum.Defs.Standing
public import NYMomentum.Lib.A.Periodic
public import NYMomentum.Support.InteractionContinuousPeriodic

/-!
# The range of the periodized interaction

The periodized interaction vanishes where one coordinate is farther than `R` from the origin; it is
nonzero somewhere if `W ≠ 0` and `L > 2R` (tex 741-752).
-/

open MeasureTheory Filter Topology

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

omit [Fact (0 < L)] in
theorem interaction_eq_zero (W : Interaction d R) {x : Space d} (i : Fin d) (h : R < |x i|) :
    W.toFun x = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hx => ?_
  have h1 := W.support' hx
  rw [mem_closedBall_zero_iff] at h1
  have h2 := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at h2
  linarith

/-- `W_L` vanishes where one coordinate has distance larger than `R` from zero. -/
theorem periodic_eq_zero (W : Interaction d R) {x : Torus d L} (i : Fin d) (h : R < ‖x i‖) :
    W.periodic L x = 0 := by
  obtain ⟨y, rfl⟩ := (A.isOpenQuotientMap_coe_torus (d := d) (L := L)).surjective x
  rw [A.periodic_coe]
  refine (tsum_congr fun k => interaction_eq_zero W i ?_).trans tsum_zero
  refine h.trans_le ?_
  have h1 : ((y i : ℝ) : AddCircle L) = ((y i + L * (k i : ℝ) : ℝ) : AddCircle L) := by
    rw [AddCircle.coe_add, mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, add_zero]
  change ‖((y i : ℝ) : AddCircle L)‖ ≤ |y i + L * (k i : ℝ)|
  rw [h1]
  exact QuotientAddGroup.norm_mk_le_norm

/-- The periodized interaction is not identically zero. -/
theorem exists_periodic_ne_zero (W : Interaction d R) (hW : W.toFun ≠ 0) (hR : 2 * R < L) :
    ∃ x : Torus d L, W.periodic L x ≠ 0 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hW
  have hb : ∀ i, |y i| ≤ R := fun i => by
    by_contra! h
    exact hy (interaction_eq_zero W i h)
  refine ⟨fun i => (y i : AddCircle L), ?_⟩
  rw [A.periodic_coe W (fun i => y i), tsum_eq_single 0]
  · have h0 : (WithLp.toLp 2 fun i => L * ((0 : Mode d) i : ℝ)) = (0 : Space d) := by
      ext i; simp
    rw [h0, add_zero]
    exact hy
  · intro k hk
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    refine interaction_eq_zero W i ?_
    change R < |y i + L * (k i : ℝ)|
    have hL : 0 < L := Fact.out
    have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hi
    have h2 : L ≤ |L * (k i : ℝ)| := by
      rw [abs_mul, abs_of_pos hL]
      exact le_mul_of_one_le_right hL.le h1
    have h3 := abs_sub_abs_le_abs_sub (L * (k i : ℝ)) (-(y i))
    rw [abs_neg, sub_neg_eq_add, add_comm (L * (k i : ℝ))] at h3
    linarith [hb i]

/-- The set of torus points with a coordinate farther than `R` from zero. -/
@[expose] def farSet (d : ℕ) (L R : ℝ) : Set (Torus d L) := {x | ∃ i, R < ‖x i‖}

omit [Fact (0 < L)] in
theorem isOpen_farSet : IsOpen (farSet d L R) := by
  have h : farSet d L R = ⋃ i, {x : Torus d L | R < ‖x i‖} := by
    ext x; simp [farSet]
  rw [h]
  exact isOpen_iUnion fun i => isOpen_lt continuous_const (continuous_apply i).norm

omit [Fact (0 < L)] in
theorem neg_mem_farSet {x : Torus d L} (h : x ∈ farSet d L R) : -x ∈ farSet d L R := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by simpa using hi⟩

/-- The far set is nonempty. -/
theorem exists_mem_farSet (hd : 1 ≤ d) (hR : 2 * R < L) : ∃ v : Torus d L, v ∈ farSet d L R := by
  have hL : 0 < L := Fact.out
  refine ⟨fun _ => ((L / 2 : ℝ) : AddCircle L), ⟨0, hd⟩, ?_⟩
  change R < ‖((L / 2 : ℝ) : AddCircle L)‖
  rw [AddCircle.norm_half_period_eq, abs_of_pos hL]
  linarith

end NYMomentum.G

end
