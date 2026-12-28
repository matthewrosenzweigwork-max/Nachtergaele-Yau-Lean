module

public import NYMomentum.Lib.E.Rep
public import NYMomentum.Lib.E.Unfold
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The Euclidean distance on the torus

`‖rep (x - y)‖` satisfies the triangle inequality, and its balls have the volume of Euclidean balls.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.K

open E

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The representative in the centred interval is the norm on the circle. -/
theorem abs_equivIco_eq (x : AddCircle L) :
    |((AddCircle.equivIco L (-(L / 2)) x : _) : ℝ)| = ‖x‖ := by
  have hL : 0 < L := Fact.out
  set s : ℝ := ((AddCircle.equivIco L (-(L / 2)) x : _) : ℝ) with hs
  have h1 := (AddCircle.equivIco L (-(L / 2)) x).2
  rw [← hs, show -(L / 2) + L = L / 2 by ring] at h1
  have h2 : ((s : ℝ) : AddCircle L) = x := AddCircle.coe_equivIco
  rw [← h2]
  refine ((AddCircle.norm_coe_eq_abs_iff L hL.ne').2 ?_).symm
  rw [abs_of_pos hL, abs_le]
  exact ⟨h1.1, h1.2.le⟩

/-- The norm of the representative. -/
theorem norm_rep (x : Torus d L) : ‖rep x‖ = √(∑ i, ‖x i‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs]
  congr 1
  exact abs_equivIco_eq (x i)

/-- The representative has minimal norm. -/
theorem norm_rep_cl_le (t : Space d) : ‖rep (cl L t)‖ ≤ ‖t‖ := by
  rw [norm_rep, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  gcongr
  exact QuotientAddGroup.norm_mk_le_norm

/-- The distance is symmetric. -/
theorem norm_rep_neg (x : Torus d L) : ‖rep (-x)‖ = ‖rep x‖ := by
  simp only [norm_rep, Pi.neg_apply, norm_neg]

/-- The triangle inequality. -/
theorem norm_rep_add_le (x y : Torus d L) : ‖rep (x + y)‖ ≤ ‖rep x‖ + ‖rep y‖ := by
  have h : cl L (rep x + rep y) = x + y := by
    funext i
    change (((rep x).ofLp i + (rep y).ofLp i : ℝ) : AddCircle L) = x i + y i
    rw [AddCircle.coe_add, coe_rep, coe_rep]
  rw [← h]
  exact (norm_rep_cl_le _).trans (norm_add_le _ _)

/-- The triangle inequality for differences. -/
theorem norm_rep_sub_le (x y z : Torus d L) :
    ‖rep (x - z)‖ ≤ ‖rep (x - y)‖ + ‖rep (y - z)‖ := by
  rw [← sub_add_sub_cancel x y z]
  exact norm_rep_add_le _ _

/-- Differences in the other order. -/
theorem norm_rep_sub_comm (x y : Torus d L) : ‖rep (x - y)‖ = ‖rep (y - x)‖ := by
  rw [← neg_sub, norm_rep_neg]

/-- The balls are measurable. -/
theorem measurableSet_repBall (r : ℝ) : MeasurableSet {x : Torus d L | ‖rep x‖ ≤ r} :=
  measurableSet_le measurable_rep.norm measurable_const

/-- The volume of a ball is at most that of a Euclidean ball. -/
theorem volume_repBall_le (r : ℝ) :
    volume {x : Torus d L | ‖rep x‖ ≤ r} ≤ volume (Metric.closedBall (0 : Space d) r) := by
  have h : {x : Torus d L | ‖rep x‖ ≤ r} = rep ⁻¹' Metric.closedBall (0 : Space d) r := by
    ext x; simp
  rw [h, measurePreserving_rep.measure_preimage measurableSet_closedBall.nullMeasurableSet]
  exact Measure.restrict_apply_le _ _

/-- The volume of a small ball is that of a Euclidean ball. -/
theorem volume_repBall {r : ℝ} (hr : 2 * r < L) :
    volume {x : Torus d L | ‖rep x‖ ≤ r} = volume (Metric.closedBall (0 : Space d) r) := by
  have h : {x : Torus d L | ‖rep x‖ ≤ r} = rep ⁻¹' Metric.closedBall (0 : Space d) r := by
    ext x; simp
  rw [h, measurePreserving_rep.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    Measure.restrict_apply measurableSet_closedBall, Set.inter_eq_left.2]
  intro x hx
  refine mem_cube_of_norm_lt ?_
  rw [mem_closedBall_zero_iff] at hx
  linarith

end NYMomentum.K

end
