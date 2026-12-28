module

public import NYMomentum.Defs.Cc
public import NYMomentum.Defs.CcBox
public import NYMomentum.Defs.Rep
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The centred representative of a point of the torus

`rep` is measurable and preserves measure onto the centred cube; a continuous function of compact
support, placed on the torus, is square integrable.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.E

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The centred half-open cube of side `L`. -/
@[expose] def cube (d : ℕ) (L : ℝ) : Set (Space d) :=
  {x | ∀ i, x.ofLp i ∈ Set.Ico (-(L / 2)) (L / 2)}

/-- The representative map is measurable. -/
theorem measurable_rep : Measurable (rep : Torus d L → Space d) := by
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => ?_)
  exact measurable_subtypeVal.comp ((AddCircle.measurableEquivIco L (-(L / 2))).measurable.comp
    (measurable_pi_apply i))

/-- In one dimension the representative map preserves measure onto the centred interval. -/
theorem measurePreserving_rep1 :
    MeasurePreserving (fun x : AddCircle L => ((AddCircle.equivIco L (-(L / 2)) x : _) : ℝ))
      volume (volume.restrict (Set.Ico (-(L / 2)) (L / 2))) := by
  have hm : Measurable fun x : AddCircle L => ((AddCircle.equivIco L (-(L / 2)) x : _) : ℝ) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco L (-(L / 2))).measurable
  have hL : -(L / 2) + L = L / 2 := by ring
  have h := AddCircle.measurePreserving_mk L (-(L / 2))
  rw [hL, ← Measure.restrict_congr_set (Ico_ae_eq_Ioc (a := -(L / 2)) (b := L / 2))] at h
  refine ⟨hm, ?_⟩
  rw [← h.map_eq, Measure.map_map hm h.measurable]
  conv_rhs => rw [← Measure.map_id (μ := volume.restrict (Set.Ico (-(L / 2)) (L / 2)))]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  have hx' : x ∈ Set.Ico (-(L / 2)) (-(L / 2) + L) := by rwa [hL]
  exact AddCircle.equivIco_coe_of_mem hx'

/-- The representative map preserves measure onto the centred cube. -/
theorem measurePreserving_rep :
    MeasurePreserving (rep : Torus d L → Space d) volume (volume.restrict (cube d L)) := by
  have h1 : MeasurePreserving (fun (x : Torus d L) (i : Fin d) =>
      ((AddCircle.equivIco L (-(L / 2)) (x i) : _) : ℝ)) volume
      (Measure.pi fun _ : Fin d => volume.restrict (Set.Ico (-(L / 2)) (L / 2))) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_rep1
  rw [← Measure.restrict_pi_pi] at h1
  have h2 := (PiLp.volume_preserving_toLp (Fin d)).restrict_image_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    (Set.univ.pi fun _ : Fin d => Set.Ico (-(L / 2)) (L / 2))
  have h3 : (WithLp.toLp 2 : (Fin d → ℝ) → Space d) ''
      (Set.univ.pi fun _ : Fin d => Set.Ico (-(L / 2)) (L / 2)) = cube d L := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (Set.mem_univ i)
    · intro hx
      exact ⟨x.ofLp, fun i _ => hx i, rfl⟩
  rw [h3] at h2
  exact h2.comp h1

/-- The class of the representative is the point. -/
theorem coe_rep (x : Torus d L) (i : Fin d) : (((rep x).ofLp i : ℝ) : AddCircle L) = x i :=
  AddCircle.coe_equivIco

/-- The representative of the class of a point in the cube is the point. -/
theorem rep_coe {x : Space d} (hx : x ∈ cube d L) :
    rep (fun i => ((x.ofLp i : ℝ) : AddCircle L)) = x := by
  have hL : -(L / 2) + L = L / 2 := by ring
  ext i
  have hx' : x.ofLp i ∈ Set.Ico (-(L / 2)) (-(L / 2) + L) := by rw [hL]; exact hx i
  exact AddCircle.equivIco_coe_of_mem hx'

/-- The representative lies in the cube. -/
theorem rep_mem_cube (x : Torus d L) : rep x ∈ cube d L := by
  intro i
  have h := (AddCircle.equivIco L (-(L / 2)) (x i)).2
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- A continuous function of compact support is bounded. -/
theorem Cc_bounded (f : Cc d) : ∃ C, ∀ x, ‖f.1 x‖ ≤ C :=
  f.2.1.bounded_above_of_compact_support f.2.2

/-- A boxed function is measurable. -/
theorem measurable_box (f : Cc d) (y : Torus d L) : Measurable (f.box L y) :=
  f.2.1.measurable.comp (measurable_rep.comp (measurable_id.sub_const y))

/-- A boxed function is square integrable. -/
theorem memLp_box_aux (f : Cc d) (y : Torus d L) :
    MemLp (f.box L y) 2 (volume : Measure (Torus d L)) := by
  obtain ⟨C, hC⟩ := Cc_bounded f
  exact MemLp.of_bound (measurable_box f y).aestronglyMeasurable C (ae_of_all _ fun x => hC _)

end NYMomentum.E

end
