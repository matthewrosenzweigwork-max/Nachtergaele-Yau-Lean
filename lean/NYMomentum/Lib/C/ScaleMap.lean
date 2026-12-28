module

public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Rep
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus

/-!
# The scaling map from the torus of length `L` to the unit torus

`x ↦ rep x / L`, read in the unit torus, is a continuous surjective homomorphism, hence measurable
and quasi-measure-preserving. This gives the fields of `Multipliers.scale`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The scaling map `x ↦ rep x / L`, read in the unit torus. -/
def scaleMap (d : ℕ) (L : ℝ) [Fact (0 < L)] (x : Torus d L) : Torus d 1 :=
  fun i => (((rep x).ofLp i / L : ℝ) : AddCircle (1 : ℝ))

/-- The scaling map is the product of the rescalings `AddCircle L ≃+ AddCircle 1`. -/
theorem scaleMap_eq (x : Torus d L) :
    scaleMap d L x = fun i => AddCircle.homeomorphAddCircle L 1 (Fact.out : (0 : ℝ) < L).ne'
      one_ne_zero (x i) := by
  funext i
  have h : ((AddCircle.equivIco L (-(L / 2)) (x i) : ℝ) : AddCircle L) = x i :=
    AddCircle.coe_equivIco
  conv_rhs => rw [← h]
  rw [AddCircle.homeomorphAddCircle_apply_mk, mul_one]
  rfl

/-- The scaling map is continuous. -/
theorem continuous_scaleMap : Continuous (scaleMap d L) := by
  rw [show scaleMap d L = _ from funext scaleMap_eq]
  fun_prop

/-- The scaling map as an additive homomorphism. -/
def scaleHom (d : ℕ) (L : ℝ) [Fact (0 < L)] : Torus d L →+ Torus d 1 where
  toFun := scaleMap d L
  map_zero' := by
    rw [scaleMap_eq]; funext i
    exact map_zero (AddCircle.equivAddCircle L 1 (Fact.out : (0 : ℝ) < L).ne' one_ne_zero)
  map_add' x y := by
    simp only [scaleMap_eq]; funext i
    exact map_add (AddCircle.equivAddCircle L 1 (Fact.out : (0 : ℝ) < L).ne' one_ne_zero) _ _

/-- The scaling map is surjective. -/
theorem surjective_scaleMap : Function.Surjective (scaleMap d L) := by
  intro y
  refine ⟨fun i => (AddCircle.homeomorphAddCircle L 1 (Fact.out : (0 : ℝ) < L).ne'
      one_ne_zero).symm (y i), ?_⟩
  rw [scaleMap_eq]; funext i; simp

/-- The scaling map is quasi-measure-preserving. -/
theorem quasiMeasurePreserving_scaleMap :
    QuasiMeasurePreserving (scaleMap d L) volume volume := by
  have : (Measure.map (scaleMap d L) volume).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map (volume : Measure (Torus d L)) (scaleHom d L)
      continuous_scaleMap surjective_scaleMap (by simp)
  exact ⟨continuous_scaleMap.aemeasurable, Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩

end NYMomentum.C

end
