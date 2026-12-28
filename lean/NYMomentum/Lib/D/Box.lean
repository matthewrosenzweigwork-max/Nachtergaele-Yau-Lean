module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Algebra.Group.Quotient
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Lift

/-!
# The covering map `ℝⁿᵈ → Λⁿ`

The coordinate projection onto the configuration space is an open quotient map and preserves
Lebesgue measure from a fundamental box.
-/

open MeasureTheory Topology

public section

namespace NYMomentum.D

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The covering map from real coordinates to configurations. -/
@[expose] def cover (d : ℕ) (L : ℝ) (n : ℕ) (x : Fin n → Fin d → ℝ) : Config d L n :=
  fun j i => (x j i : AddCircle L)

omit [Fact (0 < L)] in
/-- `lift f` is `f` composed with the covering map. -/
theorem lift_eq_comp_cover (f : Config d L n → ℂ) : lift f = f ∘ cover d L n := rfl

omit [Fact (0 < L)] in
/-- The covering map is an open quotient map. -/
theorem isOpenQuotientMap_cover (d : ℕ) (L : ℝ) (n : ℕ) : IsOpenQuotientMap (cover d L n) :=
  IsOpenQuotientMap.piMap fun _ => IsOpenQuotientMap.piMap fun _ =>
    QuotientAddGroup.isOpenQuotientMap_mk

omit [Fact (0 < L)] in
/-- The covering map is continuous. -/
theorem continuous_cover : Continuous (cover d L n) := (isOpenQuotientMap_cover d L n).continuous

omit [Fact (0 < L)] in
/-- A function with continuous lift is continuous. -/
theorem continuous_of_continuous_lift {f : Config d L n → ℂ} (h : Continuous (lift f)) :
    Continuous f := by
  rw [lift_eq_comp_cover] at h
  exact (isOpenQuotientMap_cover d L n).continuous_comp_iff.1 h

/-- The closed fundamental box. -/
@[expose] def box (d : ℕ) (L : ℝ) (n : ℕ) : Set (Fin n → Fin d → ℝ) := Set.Icc 0 fun _ _ => L

omit [Fact (0 < L)] in
/-- The fundamental box is compact. -/
theorem isCompact_box (d : ℕ) (L : ℝ) (n : ℕ) : IsCompact (box d L n) := isCompact_Icc

/-- The one-dimensional projection preserves measure from a closed period interval. -/
theorem measurePreserving_coe_Icc :
    MeasurePreserving (β := AddCircle L) ((↑) : ℝ → AddCircle L)
      (volume.restrict (Set.Icc 0 L)) volume := by
  have h := AddCircle.measurePreserving_mk L 0
  rw [zero_add, restrict_Ioc_eq_restrict_Icc] at h
  exact h

/-- The covering map preserves measure from the fundamental box. -/
theorem measurePreserving_cover :
    MeasurePreserving (cover d L n) (volume.restrict (box d L n)) volume := by
  have h1 : MeasurePreserving (fun (y : Fin d → ℝ) (i : Fin d) => (y i : AddCircle L))
      (Measure.pi fun _ : Fin d => volume.restrict (Set.Icc 0 L)) volume :=
    measurePreserving_pi _ _ fun _ => measurePreserving_coe_Icc
  have h2 : MeasurePreserving (cover d L n)
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => volume.restrict (Set.Icc 0 L))
      volume :=
    measurePreserving_pi _ _ fun _ => h1
  have hbox : box d L n
      = Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin d => Set.Icc 0 L := by
    unfold box
    rw [← Set.pi_univ_Icc]
    refine Set.pi_congr rfl fun j _ => ?_
    rw [← Set.pi_univ_Icc]
    rfl
  have hr : volume.restrict (box d L n)
      = Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => volume.restrict (Set.Icc 0 L) := by
    rw [hbox, volume_pi, Measure.restrict_pi_pi]
    congr 1
    funext _
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hr]
  exact h2

/-- An integral over configurations is an integral of the lift over the fundamental box. -/
theorem integral_eq_setIntegral_box {f : Config d L n → ℂ} (hf : Continuous f) :
    ∫ X, f X = ∫ x in box d L n, lift f x := by
  have : BorelSpace (Config d L n) := Pi.borelSpace
  rw [← (measurePreserving_cover (d := d) (L := L) (n := n)).map_eq,
    integral_map continuous_cover.aemeasurable hf.aestronglyMeasurable, lift_eq_comp_cover]
  rfl

end NYMomentum.D

end
