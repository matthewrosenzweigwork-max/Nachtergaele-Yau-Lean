module

public import NYMomentum.Lib.H.TrigFn
public import NYMomentum.Lib.G.Push
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Pullbacks along the covering map

On compact sets of the covering space the pullback of a function on configurations, along the
covering and a selection of particles, is controlled by the function itself; null sets descend.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} {n N : ℕ}

/-- The product coordinates as a linear equivalence. -/
@[expose] noncomputable def unflE (N d : ℕ) :
    EuclideanSpace ℝ (Fin (N * d)) ≃L[ℝ] (Fin N → Fin d → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := unfl
      invFun := fun f => WithLp.toLp 2 fun a =>
        f (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun y => by
        ext a
        change y (finProdFinEquiv ((finProdFinEquiv.symm a).1, (finProdFinEquiv.symm a).2)) = y a
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun f => by
        funext k i
        change f (finProdFinEquiv.symm (finProdFinEquiv (k, i))).1
          (finProdFinEquiv.symm (finProdFinEquiv (k, i))).2 = f k i
        rw [Equiv.symm_apply_apply] }

theorem unflE_apply (y : EuclideanSpace ℝ (Fin (N * d))) : unflE N d y = unfl y := rfl

theorem continuous_unfl : Continuous (unfl : EuclideanSpace ℝ (Fin (N * d)) → _) :=
  (unflE N d).continuous

theorem continuous_cov : Continuous (cov d L N) := D.continuous_cover.comp continuous_unfl

instance instHaarUnfl :
    (Measure.map (unflE N d) (volume : Measure (EuclideanSpace ℝ (Fin (N * d))))).IsAddHaarMeasure :=
  (unflE N d).isAddHaarMeasure_map _

instance instHaarReal : (volume : Measure (Fin N → Fin d → ℝ)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure fun _ : Fin N => (volume : Measure (Fin d → ℝ))

theorem exists_map_unfl_eq (N d : ℕ) : ∃ c : ℝ≥0∞, c ≠ ∞ ∧
    Measure.map (unflE N d) (volume : Measure (EuclideanSpace ℝ (Fin (N * d)))) = c • volume :=
  ⟨_, ENNReal.coe_ne_top, Measure.isAddLeftInvariant_eq_smul _ _⟩

theorem exists_eq_map_unfl (N d : ℕ) : ∃ c : ℝ≥0∞,
    (volume : Measure (Fin N → Fin d → ℝ)) =
      c • Measure.map (unflE N d) (volume : Measure (EuclideanSpace ℝ (Fin (N * d)))) :=
  ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩

variable [Fact (0 < L)]

/-- Null sets descend along the covering map. -/
theorem ae_config_of_cov {Z : Set (Config d L N)} (hZ : MeasurableSet Z)
    (h : ∀ᵐ y : EuclideanSpace ℝ (Fin (N * d)), cov d L N y ∉ Z) : ∀ᵐ Y : Config d L N, Y ∉ Z := by
  have hc : Measurable (D.cover d L N) := D.continuous_cover.measurable
  obtain ⟨c, hcv⟩ := exists_eq_map_unfl N d
  have h1 : ∀ᵐ x : Fin N → Fin d → ℝ, D.cover d L N x ∉ Z := by
    rw [hcv]
    refine Measure.ae_smul_measure ?_ c
    exact (ae_map_iff (unflE N d).continuous.aemeasurable (hc hZ.compl)).2 h
  rw [← (D.measurePreserving_cover (d := d) (L := L) (n := N)).map_eq]
  exact (ae_map_iff hc.aemeasurable hZ.compl).2 (ae_restrict_of_ae h1)

/-- The volume of a cylinder over a set of selected particles. -/
theorem volume_preimage_comp {ι : Fin n → Fin N} (hι : Function.Injective ι)
    {s : Set (Config d L n)} (hs : MeasurableSet s) :
    volume {Y : Config d L N | Y ∘ ι ∈ s} =
      ENNReal.ofReal (((L ^ d) ^ n)⁻¹) * (volume s * volume (Set.univ : Set (Config d L N))) := by
  have hm : Measurable fun Y : Config d L N => Y ∘ ι :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  change volume ((fun Y : Config d L N => Y ∘ ι) ⁻¹' s) = _
  rw [← (G.measurePreserving_glue (d := d) (L := L) ι).measure_preimage (hm hs).nullMeasurableSet,
    _root_.smul_apply, smul_eq_mul, ← Measure.prod_prod]
  congr 2
  ext p
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
  rw [G.glue_comp hι]

/-- On compact sets the pullback of the volume is dominated. -/
theorem exists_pull_le {ι : Fin n → Fin N} (hι : Function.Injective ι)
    {K : Set (EuclideanSpace ℝ (Fin (N * d)))} (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : Set (Config d L n), MeasurableSet s →
      volume (K ∩ {y | cov d L N y ∘ ι ∈ s}) ≤ C * volume s := by
  have hL : 0 < L := Fact.out
  have hcov : Measurable (cov d L N) := continuous_cov.measurable
  have hι' : Measurable fun Y : Config d L N => Y ∘ ι :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  refine hK.induction_on ⟨0, ENNReal.zero_ne_top, fun s _ => by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C, hC, h⟩
    exact ⟨C, hC, fun u hu => (measure_mono (Set.inter_subset_inter_left _ hst)).trans (h u hu)⟩
  · rintro s t ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨C + C', ENNReal.add_ne_top.2 ⟨hC, hC'⟩, fun u hu => ?_⟩
    rw [Set.union_inter_distrib_right, add_mul]
    exact (measure_union_le _ _).trans (add_le_add (h u hu) (h' u hu))
  · intro x _
    obtain ⟨c, hc, hmap⟩ := exists_map_unfl_eq N d
    set a : Fin N → Fin d → ℝ := unfl x - fun _ _ => L / 2 with ha
    refine ⟨{y | unfl y - a ∈ D.box d L N}, mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
    · have ho : IsOpen {y : EuclideanSpace ℝ (Fin (N * d)) |
          ∀ k i, 0 < unfl y k i - a k i ∧ unfl y k i - a k i < L} := by
        simp only [Set.ofPred_forall]
        refine isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun i => ?_
        have h1 : Continuous fun y : EuclideanSpace ℝ (Fin (N * d)) => unfl y k i - a k i :=
          ((continuous_apply i).comp ((continuous_apply k).comp continuous_unfl)).sub
            continuous_const
        exact (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)
      refine mem_of_superset (ho.mem_nhds fun k i => ?_) fun y hy => ?_
      · simp only [ha, Pi.sub_apply, sub_sub_cancel]
        constructor <;> linarith
      · exact Set.mem_Icc.2 ⟨fun k i => (hy k i).1.le, fun k i => (hy k i).2.le⟩
    · refine ⟨c * (ENNReal.ofReal (((L ^ d) ^ n)⁻¹) * volume (Set.univ : Set (Config d L N))),
        ENNReal.mul_ne_top hc (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        fun s hs => le_of_eq ?_⟩
      have hm1 : MeasurableSet {Y : Config d L N | Y ∘ ι ∈ s} := hι' hs
      have hcm : Measurable (D.cover d L N) := D.continuous_cover.measurable
      have hbm : MeasurableSet (D.box d L N) := measurableSet_Icc
      have hS : MeasurableSet {z : Fin N → Fin d → ℝ | z - a ∈ D.box d L N ∧
          D.cover d L N z ∘ ι ∈ s} :=
        ((measurable_id.sub_const a) hbm).inter (hcm hm1)
      have e1 : ({y | unfl y - a ∈ D.box d L N} ∩ {y | cov d L N y ∘ ι ∈ s} :
          Set (EuclideanSpace ℝ (Fin (N * d)))) = unflE N d ⁻¹'
            {z | z - a ∈ D.box d L N ∧ D.cover d L N z ∘ ι ∈ s} := rfl
      have e2 : volume {z : Fin N → Fin d → ℝ | z - a ∈ D.box d L N ∧
          D.cover d L N z ∘ ι ∈ s} = volume {Y : Config d L N | Y ∘ ι ∈ s} := by
        rw [← measure_preimage_add_right volume a]
        have hm2 : MeasurableSet {Y : Config d L N | (Y + D.cover d L N a) ∘ ι ∈ s} :=
          (measurable_id.add_const _) hm1
        have e3 : (fun z => z + a) ⁻¹' {z : Fin N → Fin d → ℝ | z - a ∈ D.box d L N ∧
            D.cover d L N z ∘ ι ∈ s} =
            D.cover d L N ⁻¹' {Y | (Y + D.cover d L N a) ∘ ι ∈ s} ∩ D.box d L N := by
          ext z
          have h1 : D.cover d L N (z + a) = D.cover d L N z + D.cover d L N a := by
            funext j i; exact AddCircle.coe_add L _ _
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, add_sub_cancel_right,
            h1]
          exact and_comm
        rw [e3, ← Measure.restrict_apply (hcm hm2),
          D.measurePreserving_cover.measure_preimage hm2.nullMeasurableSet]
        exact measure_preimage_add_right volume (D.cover d L N a) {Y | Y ∘ ι ∈ s}
      rw [e1, ← Measure.map_apply (unflE N d).continuous.measurable hS, hmap, _root_.smul_apply,
        smul_eq_mul, e2, volume_preimage_comp hι hs]
      ring

/-- The `L²` bound for pullbacks on compact sets. -/
theorem exists_eLpNorm_pull_le {ι : Fin n → Fin N} (hι : Function.Injective ι)
    {K : Set (EuclideanSpace ℝ (Fin (N * d)))} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Config d L n → ℂ, AEStronglyMeasurable f volume →
      AEStronglyMeasurable (fun y => f (cov d L N y ∘ ι)) (volume.restrict K) ∧
      eLpNorm (fun y => f (cov d L N y ∘ ι)) 2 (volume.restrict K) ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  obtain ⟨C, hC, h⟩ := exists_pull_le (L := L) hι hK
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin (N * d)) => cov d L N y ∘ ι :=
    (measurable_pi_iff.2 fun j => measurable_pi_apply _ :
      Measurable fun Y : Config d L N => Y ∘ ι).comp continuous_cov.measurable
  have hle : Measure.map (fun y => cov d L N y ∘ ι) (volume.restrict K) ≤
      C • (volume : Measure (Config d L n)) := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Set.inter_comm, _root_.smul_apply,
      smul_eq_mul]
    exact h s hs
  have hC' : C ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC
  refine ⟨(C ^ (1 / (2 : ℝ≥0∞)).toReal).toReal, ENNReal.toReal_nonneg, fun f hf => ?_⟩
  have hf' : AEStronglyMeasurable f (Measure.map (fun y => cov d L N y ∘ ι) (volume.restrict K)) :=
    (hf.smul_measure C).mono_measure hle
  refine ⟨hf'.comp_measurable hm, ?_⟩
  have e := eLpNorm_map_measure (p := 2) hf' hm.aemeasurable
  change eLpNorm (f ∘ fun y => cov d L N y ∘ ι) 2 _ ≤ _
  rw [← e, ENNReal.ofReal_toReal hC']
  refine (eLpNorm_mono_measure f hle).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top (by simp) f C hf, smul_eq_mul]

end NYMomentum.H

end
