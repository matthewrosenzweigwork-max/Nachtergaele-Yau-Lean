module

public import NYMomentum.Lib.I.SemiAbstract
public import NYMomentum.Lib.I.ConstMult
public import NYMomentum.Defs.MultipliersScale

/-!
# Scaling and modulation

The unitary `L²(T_1) → L²(T_L)` which maps the plane wave `l` to the plane wave `l + k`. It
intertwines the multiplication by `a` with the multiplication by `a(· / L)`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The scaling map multiplies the volume by `L^d`. -/
theorem map_scaleMap : Measure.map (C.scaleMap d L) volume =
    ENNReal.ofReal (L ^ d) • (volume : Measure (Torus d 1)) := by
  have hL : 0 < L := Fact.out
  have : (Measure.map (C.scaleMap d L) volume).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map (volume : Measure (Torus d L)) (C.scaleHom d L)
      C.continuous_scaleMap C.surjective_scaleMap (by simp)
  obtain ⟨c, h⟩ : ∃ c : NNReal, Measure.map (C.scaleMap d L) volume =
      c • (volume : Measure (Torus d 1)) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul (Measure.map (C.scaleMap d L) volume)
      (volume : Measure (Torus d 1))⟩
  have h1 := congrArg (fun μ : Measure (Torus d 1) => μ Set.univ) h
  have h3 : Measure.map (C.scaleMap d L) volume Set.univ = ENNReal.ofReal L ^ d := by
    rw [Measure.map_apply C.continuous_scaleMap.measurable MeasurableSet.univ, Set.preimage_univ,
      volume_pi, Measure.pi_univ]
    simp
  have h4 : (volume : Measure (Torus d 1)) Set.univ = 1 := by
    rw [volume_pi, Measure.pi_univ]
    simp
  have h2 : ENNReal.ofReal (L ^ d) = (c : ℝ≥0∞) := by
    rw [ENNReal.ofReal_pow hL.le, ← h3]
    refine h1.trans ?_
    change (c : ℝ≥0∞) * (volume : Measure (Torus d 1)) Set.univ = c
    rw [h4, mul_one]
  rw [h, h2]
  rfl

theorem integral_scaleMap {F : Torus d 1 → ℂ} (hF : AEStronglyMeasurable F volume) :
    ∫ x : Torus d L, F (C.scaleMap d L x) = ((L ^ d : ℝ) : ℂ) * ∫ y, F y := by
  have hL : 0 < L := Fact.out
  have h1 : AEStronglyMeasurable F (Measure.map (C.scaleMap d L) volume) := by
    rw [map_scaleMap]; exact hF.smul_measure _
  rw [← integral_map C.continuous_scaleMap.aemeasurable h1, map_scaleMap, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

/-- Integrals over the one-particle configurations. -/
theorem integral_config_one {F : Config d L 1 → ℂ} (hF : AEStronglyMeasurable F volume) :
    ∫ X : Config d L 1, F X = ∫ x : Torus d L, F fun _ => x := by
  have h := measurePreserving_diag (d := d) (L := L)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (by rwa [h.map_eq])]

theorem fourier_scaleMap (k : ℤ) (x : Torus d L) (i : Fin d) :
    AddCircle.fourier k (C.scaleMap d L x i) = AddCircle.fourier k (x i) := by
  have h : (((rep x).ofLp i : ℝ) : AddCircle L) = x i := AddCircle.coe_equivIco
  conv_rhs => rw [← h]
  change AddCircle.fourier k (((rep x).ofLp i / L : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- Modulated plane waves. -/
theorem planeWave_shift (k : Mode d) (K K' : Fin 1 → Mode d) (x : Torus d L) :
    conj (planeWave L (fun j => K j + k) fun _ => x) * planeWave L (fun j => K' j + k) (fun _ => x) =
      (((L ^ d)⁻¹ : ℝ) : ℂ) * (conj (planeWave 1 K fun _ => C.scaleMap d L x) *
        planeWave 1 K' fun _ => C.scaleMap d L x) := by
  have hL : 0 < L := Fact.out
  have h1 : (L ^ (-((1 : ℕ) * d : ℝ) / 2)) * (L ^ (-((1 : ℕ) * d : ℝ) / 2)) = (L ^ d)⁻¹ := by
    rw [← Real.rpow_add hL, ← Real.rpow_natCast, ← Real.rpow_neg hL.le]
    congr 1; push_cast; ring
  have h2 (i : Fin d) (a b : ℤ) : conj (AddCircle.fourier (a + k i) (x i)) *
      AddCircle.fourier (b + k i) (x i) =
      conj (AddCircle.fourier a (x i)) * AddCircle.fourier b (x i) := by
    have h3 : conj (AddCircle.fourier (k i) (x i)) * AddCircle.fourier (k i) (x i) = (1 : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, AddCircle.fourier_apply,
        Circle.norm_coe]
      simp
    rw [AddCircle.fourier_add, AddCircle.fourier_add, map_mul]
    linear_combination (conj (AddCircle.fourier a (x i)) * AddCircle.fourier b (x i)) * h3
  have h4 : ∏ i, (conj (AddCircle.fourier (K 0 i + k i) (x i)) *
      AddCircle.fourier (K' 0 i + k i) (x i)) =
      ∏ i, (conj (AddCircle.fourier (K 0 i) (x i)) * AddCircle.fourier (K' 0 i) (x i)) :=
    Finset.prod_congr rfl fun i _ => h2 i _ _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at h4
  unfold planeWave
  simp only [Fin.prod_univ_one, Fin.isValue, fourier_scaleMap, map_mul, Complex.conj_ofReal, map_prod,
    Real.one_rpow, Complex.ofReal_one, one_mul, Pi.add_apply]
  rw [← h4, ← h1, Complex.ofReal_mul]
  ring

/-- Matrix elements of the scaled multiplication operators between modulated plane waves. -/
theorem inner_mulOp_shift {a : Torus d 1 → ℝ} (ha : Measurable a)
    (ha1 : C.BddMeas fun X : Config d 1 1 => a (X 0))
    (haL : C.BddMeas fun X : Config d L 1 => a (C.scaleMap d L (X 0))) (k : Mode d)
    (K K' : Fin 1 → Mode d) :
    ⟪A.planeBasis d L 1 (fun j => K j + k), C.mulOp (fun X => a (C.scaleMap d L (X 0)))
      (A.planeBasis d L 1 fun j => K' j + k)⟫_ℂ =
      ⟪A.planeBasis d 1 1 K, C.mulOp (fun X => a (X 0)) (A.planeBasis d 1 1 K')⟫_ℂ := by
  have hL : 0 < L := Fact.out
  have hcont (L : ℝ) [Fact (0 < L)] (K : Fin 1 → Mode d) : Continuous (planeWave L K) := by
    unfold planeWave; fun_prop
  have hdiag (L : ℝ) : Continuous fun (x : Torus d L) (_ : Fin 1) => x := by fun_prop
  rw [C.inner_mulOp haL, C.inner_mulOp ha1]
  have e1 : ∫ X, ((a (C.scaleMap d L (X 0)) : ℝ) : ℂ) *
      (conj (A.planeBasis d L 1 (fun j => K j + k) X) * A.planeBasis d L 1 (fun j => K' j + k) X) =
      ∫ X : Config d L 1, ((a (C.scaleMap d L (X 0)) : ℝ) : ℂ) *
        (conj (planeWave L (fun j => K j + k) X) * planeWave L (fun j => K' j + k) X) := by
    refine integral_congr_ae ?_
    filter_upwards [A.coeFn_planeBasis (L := L) fun j => K j + k,
      A.coeFn_planeBasis (L := L) fun j => K' j + k] with X h1 h2
    rw [h1, h2]
  have e2 : ∫ X, ((a (X 0) : ℝ) : ℂ) * (conj (A.planeBasis d 1 1 K X) * A.planeBasis d 1 1 K' X) =
      ∫ X : Config d 1 1, ((a (X 0) : ℝ) : ℂ) * (conj (planeWave 1 K X) * planeWave 1 K' X) := by
    refine integral_congr_ae ?_
    filter_upwards [A.coeFn_planeBasis (L := 1) K, A.coeFn_planeBasis (L := 1) K'] with X h1 h2
    rw [h1, h2]
  have m0 (L : ℝ) [Fact (0 < L)] (K K' : Fin 1 → Mode d) :
      Measurable fun X : Config d L 1 => conj (planeWave L K X) * planeWave L K' X :=
    ((Complex.continuous_conj.comp (hcont L K)).mul (hcont L K')).measurable
  have m1 : Measurable fun X : Config d L 1 => ((a (C.scaleMap d L (X 0)) : ℝ) : ℂ) *
        (conj (planeWave L (fun j => K j + k) X) * planeWave L (fun j => K' j + k) X) := by
    have h1 : Measurable fun X : Config d L 1 => a (C.scaleMap d L (X 0)) :=
      ha.comp (C.continuous_scaleMap.measurable.comp (measurable_pi_apply 0))
    exact (Complex.measurable_ofReal.comp h1).mul (m0 L _ _)
  have m2 : Measurable fun X : Config d 1 1 => ((a (X 0) : ℝ) : ℂ) *
        (conj (planeWave 1 K X) * planeWave 1 K' X) := by
    have h1 : Measurable fun X : Config d 1 1 => a (X 0) := ha.comp (measurable_pi_apply 0)
    exact (Complex.measurable_ofReal.comp h1).mul (m0 1 _ _)
  rw [e1, e2, integral_config_one m1.aestronglyMeasurable,
    integral_config_one m2.aestronglyMeasurable]
  simp only [planeWave_shift]
  have m3 := (m2.comp (hdiag 1).measurable).aestronglyMeasurable (μ := volume)
  have h3 := integral_scaleMap (L := L) (F := fun y : Torus d 1 => ((a y : ℝ) : ℂ) *
    (conj (planeWave 1 K fun _ => y) * planeWave 1 K' fun _ => y)) m3
  have h4 : ((L ^ d : ℝ) : ℂ) ≠ 0 := by
    have : L ^ d ≠ 0 := by positivity
    exact_mod_cast this
  rw [← mul_right_inj' h4, ← h3, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [Complex.ofReal_inv]
  field_simp

/-- The unitary which maps the plane wave `l` of the unit torus to the plane wave `l + k`. -/
noncomputable def modU (d : ℕ) (L : ℝ) [Fact (0 < L)] (k : Mode d) : L2 d 1 1 ≃ₗᵢ[ℂ] L2 d L 1 :=
  (A.planeBasis d 1 1).repr.trans ((A.planeBasis d L 1).reindex
    (Equiv.addRight fun _ : Fin 1 => k).symm).repr.symm

theorem modU_planeBasis (k : Mode d) (K : Fin 1 → Mode d) :
    modU d L k (A.planeBasis d 1 1 K) = A.planeBasis d L 1 fun j => K j + k := by
  rw [modU, LinearIsometryEquiv.trans_apply, HilbertBasis.repr_self, HilbertBasis.repr_symm_single,
    HilbertBasis.reindex_apply]
  rfl

theorem coeff_modU (k : Mode d) (u : L2 d 1 1) (K : Fin 1 → Mode d) :
    coeff (modU d L k u) (fun j => K j + k) = coeff u K := by
  rw [A.coeff_eq_inner, A.coeff_eq_inner, ← modU_planeBasis, LinearIsometryEquiv.inner_map_map]

/-- Two bounded operators with the same matrix elements in a Hilbert basis are equal. -/
theorem clm_ext_inner {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis κ ℂ H) {S T : H →L[ℂ] H}
    (h : ∀ k l, ⟪b k, S (b l)⟫_ℂ = ⟪b k, T (b l)⟫_ℂ) : S = T := by
  refine clm_ext_basis b fun l => b.repr.injective (lp.ext (funext fun k => ?_))
  rw [b.repr_apply_apply, b.repr_apply_apply, h]

/-- The unitary intertwines `a` and `a(· / L)`. -/
theorem inner_mulOp_modU {a : Torus d 1 → ℝ} (ha : Measurable a)
    (ha1 : C.BddMeas fun X : Config d 1 1 => a (X 0))
    (haL : C.BddMeas fun X : Config d L 1 => a (C.scaleMap d L (X 0))) (k : Mode d)
    (u v : L2 d 1 1) :
    ⟪modU d L k u, C.mulOp (fun X => a (C.scaleMap d L (X 0))) (modU d L k v)⟫_ℂ =
      ⟪u, C.mulOp (fun X => a (X 0)) v⟫_ℂ := by
  set U : L2 d 1 1 →L[ℂ] L2 d L 1 := (modU d L k).toContinuousLinearEquiv.toContinuousLinearMap
  have h : U.adjoint ∘L C.mulOp (fun X => a (C.scaleMap d L (X 0))) ∘L U =
      C.mulOp fun X => a (X 0) := by
    refine clm_ext_inner (A.planeBasis d 1 1) fun K K' => ?_
    change ⟪_, U.adjoint (C.mulOp _ (U _))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪modU d L k _, C.mulOp _ (modU d L k _)⟫_ℂ = _
    rw [modU_planeBasis, modU_planeBasis, inner_mulOp_shift ha ha1 haL]
  have h1 := congrArg (fun T => ⟪u, T v⟫_ℂ) h
  refine Eq.trans ?_ h1
  exact (ContinuousLinearMap.adjoint_inner_right U u _).symm

end NYMomentum.I

end
