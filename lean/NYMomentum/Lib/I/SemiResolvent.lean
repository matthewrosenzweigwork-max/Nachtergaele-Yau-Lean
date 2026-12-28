module

public import NYMomentum.Lib.I.SemiScale
public import NYMomentum.Lib.I.LiteralPlancherel
public import NYMomentum.Lib.C.FormBounds

/-!
# The free one-particle resolvent in rescaled variables

For the multipliers `m(· / L)` the resolvent of `K_1` and the one-particle density matrix are
transported to `L²(T_1)` by the unitary `modU`, which maps the constant to the plane wave `k`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {βs : ℝ}

/-- `z ↦ (1 + e^{1/z - C})^{-1}`, extended by `0` at `z = 0`. -/
@[expose] noncomputable def phiC (C z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else 1 / (1 + Real.exp (z⁻¹ - C))

theorem phiC_of_pos (C : ℝ) {z : ℝ} (hz : 0 < z) : phiC C z = 1 / (1 + Real.exp (z⁻¹ - C)) := by
  rw [phiC, ite_eq_right (not_le.2 hz)]

theorem measurable_phiC (C : ℝ) : Measurable (phiC C) := by
  unfold phiC
  exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

theorem continuous_phiC (C : ℝ) : Continuous (phiC C) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy z 0 with hz | hz | hz
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hz] with y hy
    rw [phiC, ite_eq_left (le_of_lt hy)]
  · subst hz
    have h0 : phiC C 0 = 0 := by rw [phiC, ite_eq_left le_rfl]
    have hs : 𝓝 (0 : ℝ) = 𝓝[≤] 0 ⊔ 𝓝[>] 0 := (nhdsLE_sup_nhdsGT 0).symm
    change Tendsto (phiC C) (𝓝 0) (𝓝 (phiC C 0))
    rw [h0]
    refine Tendsto.mono_left (Tendsto.sup (x₁ := 𝓝[≤] 0) (x₂ := 𝓝[>] 0) ?_ ?_) hs.le
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [phiC, ite_eq_left (show y ≤ 0 from hy)]
    · have h1 : Tendsto (fun z : ℝ => 1 / (1 + Real.exp (z⁻¹ - C))) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun z : ℝ => 1 + Real.exp (z⁻¹ - C)) (𝓝[>] 0) atTop :=
          tendsto_atTop_add_const_left _ _ (Real.tendsto_exp_atTop.comp
            (tendsto_atTop_add_const_right _ _ tendsto_inv_nhdsGT_zero))
        simp only [one_div]
        exact h2.inv_tendsto_atTop
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [phiC_of_pos C hy]
  · have h1 : ContinuousAt (fun z : ℝ => 1 / (1 + Real.exp (z⁻¹ - C))) z := by
      have : (1 + Real.exp (z⁻¹ - C)) ≠ 0 := by positivity
      exact continuousAt_const.div (continuousAt_const.add
        (Real.continuous_exp.continuousAt.comp ((continuousAt_inv₀ hz.ne').sub continuousAt_const)))
        this
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds hz] with y hy
    rw [phiC_of_pos C hy]

/-- Multiplication by `β` on `L²(T_1)`. -/
@[expose] noncomputable def opB (m : Multipliers d L βs) : L2 d L 1 →L[ℂ] L2 d L 1 :=
  C.mulOp (C.symB m 0)

/-- Multiplication by `ξ_i` on `L²(T_1)`. -/
@[expose] noncomputable def opX (m : Multipliers d L βs) (i : Fin d) : L2 d L 1 →L[ℂ] L2 d L 1 :=
  C.mulOp (C.symX m 0 i)

/-- Multiplication by `ζ` on `L²(T_1)`. -/
@[expose] noncomputable def opZ (m : Multipliers d L βs) : L2 d L 1 →L[ℂ] L2 d L 1 :=
  C.mulOp (C.symZ m 0)

theorem localForm_free_one (m : Multipliers d L βs) (f g : L2 d L 1)
    (Df Dg : Fin 1 → Fin d → L2 d L 1) :
    localForm (freeInteraction d) m f g Df Dg = oForm (opB m) (opX m) (opZ m) f g (Df 0) (Dg 0) := by
  rw [C.localForm_eq, inner_symV_free, oForm]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, add_zero]
  rfl

/-- The scaled form in rescaled variables. -/
theorem oForm_modU (m : Multipliers d 1 βs) (k : Mode d) (f g : L2 d 1 1)
    (Df Dg : Fin d → L2 d 1 1) :
    oForm (opB (m.scale L)) (opX (m.scale L)) (opZ (m.scale L)) (modU d L k f) (modU d L k g)
      (fun i => modU d L k (Df i)) (fun i => modU d L k (Dg i)) =
      oForm (opB m) (opX m) (opZ m) f g Df Dg := by
  have hB (u v : L2 d 1 1) : ⟪modU d L k u, opB (m.scale L) (modU d L k v)⟫_ℂ = ⟪u, opB m v⟫_ℂ :=
    inner_mulOp_modU m.meas.2.2 (C.bddMeas_symB m 0) (C.bddMeas_symB (m.scale L) 0) k u v
  have hZ (u v : L2 d 1 1) : ⟪modU d L k u, opZ (m.scale L) (modU d L k v)⟫_ℂ = ⟪u, opZ m v⟫_ℂ :=
    inner_mulOp_modU m.meas.1 (C.bddMeas_symZ m 0) (C.bddMeas_symZ (m.scale L) 0) k u v
  have hX (i : Fin d) (u v : L2 d 1 1) :
      ⟪modU d L k u, opX (m.scale L) i (modU d L k v)⟫_ℂ = ⟪u, opX m i v⟫_ℂ :=
    inner_mulOp_modU (a := fun x => (m.ξ x).ofLp i)
      ((EuclideanSpace.proj i).continuous.measurable.comp m.meas.2.1)
      (C.bddMeas_symX m 0 i) (C.bddMeas_symX (m.scale L) 0 i) k u v
  simp only [oForm, hB, hZ, hX]

/-- The shift constant. -/
@[expose] noncomputable def shiftC (d : ℕ) (βs Cm : ℝ) : ℝ := d * (Cm ^ 2 / βs) + |Cm| + 1

/-- Coercivity of the one-particle form. -/
theorem oForm_coercive (hβ : 0 < βs) (m : Multipliers d L βs) {Cm : ℝ}
    (hC : ∀ᵐ x, |m.ζ x| ≤ Cm ∧ ‖m.ξ x‖ ≤ Cm ∧ |m.β x| ≤ Cm) (u : L2 d L 1) (D : Fin d → L2 d L 1) :
    ‖u‖ ^ 2 + βs / 4 * ∑ i, ‖D i‖ ^ 2 ≤
      (oForm (opB m) (opX m) (opZ m) u u D D).re + shiftC d βs Cm * ‖u‖ ^ 2 := by
  have h := C.lower_bound hβ (freeInteraction d) m hC u fun _ : Fin 1 => D
  rw [inner_symV_free, localForm_free_one] at h
  simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, mul_one, Complex.zero_re,
    add_zero] at h
  rw [shiftC]
  linarith

theorem scale_bound (m : Multipliers d 1 βs) {Cm : ℝ}
    (hC : ∀ᵐ x, |m.ζ x| ≤ Cm ∧ ‖m.ξ x‖ ≤ Cm ∧ |m.β x| ≤ Cm) :
    ∀ᵐ x, |(m.scale L).ζ x| ≤ Cm ∧ ‖(m.scale L).ξ x‖ ≤ Cm ∧ |(m.scale L).β x| ≤ Cm :=
  C.quasiMeasurePreserving_scaleMap.ae hC

/-- The one-particle sector is the whole space. -/
noncomputable def sectorOne (d : ℕ) (L : ℝ) [Fact (0 < L)] : sector d L 1 ≃ₗᵢ[ℂ] L2 d L 1 :=
  LinearIsometryEquiv.ofSurjective (sector d L 1).subtypeₗᵢ fun f => ⟨⟨f, mem_sector_one f⟩, rfl⟩

theorem sectorOne_apply (f : sector d L 1) : sectorOne d L f = (f : L2 d L 1) := by
  unfold sectorOne; rfl

theorem sector_inner_smul_right {n : ℕ} (x y : sector d L n) (c : ℂ) :
    ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ := inner_smul_right (𝕜 := ℂ) x y c

theorem sector_inner_smul_left {n : ℕ} (x y : sector d L n) (c : ℂ) :
    ⟪c • x, y⟫_ℂ = conj c * ⟪x, y⟫_ℂ := inner_smul_left (𝕜 := ℂ) x y c

/-- The resolvent `(K_1 + C)^{-1}`. -/
theorem exists_resolvent (hβ : 0 < βs) (m : Multipliers d L βs) {Cm : ℝ}
    (hC : ∀ᵐ x, |m.ζ x| ≤ Cm ∧ ‖m.ξ x‖ ≤ Cm ∧ |m.β x| ≤ Cm) :
    ∃ R : sector d L 1 →L[ℂ] sector d L 1, ‖R‖ ≤ 1 ∧
      (∀ h, (R h, h - (shiftC d βs Cm : ℂ) • R h) ∈ localGraph (freeInteraction d) m 1) ∧
      ∃ (κ : Type) (b : HilbertBasis κ ℂ (sector d L 1)) (lam : κ → ℝ), ∀ a,
        (b a, (lam a : ℂ) • b a) ∈ localGraph (freeInteraction d) m 1 ∧
        1 ≤ lam a + shiftC d βs Cm ∧
        R (b a) = (((lam a + shiftC d βs Cm)⁻¹ : ℝ) : ℂ) • b a := by
  set K := localK (freeInteraction d) m 1 with hK
  set M := shiftC d βs Cm with hM
  have hsa : IsSelfAdjoint K := isSelfAdjoint_localK hβ (freeInteraction d) m 1
  have hlow (x : K.domain) : (1 - M) * ‖(x : sector d L 1)‖ ^ 2 ≤
      RCLike.re ⟪K x, (x : sector d L 1)⟫_ℂ := by
    have hg : ((x : sector d L 1), K x) ∈ localGraph (freeInteraction d) m 1 := by
      rw [← graph_localK hβ]; exact LinearPMap.mem_graph _ x
    obtain ⟨D, hD, h⟩ := hg
    have h1 := h x D hD
    have h2 := oForm_coercive hβ m hC (x : sector d L 1) (D 0)
    rw [← localForm_free_one m _ _ D D] at h2
    have h3 : (localForm (freeInteraction d) m ((x : sector d L 1) : L2 d L 1)
        ((x : sector d L 1) : L2 d L 1) D D).re = RCLike.re ⟪K x, (x : sector d L 1)⟫_ℂ := by
      rw [inner_re_symm]; exact congrArg Complex.re h1
    rw [h3] at h2
    have h4 : 0 ≤ βs / 4 * ∑ i, ‖D 0 i‖ ^ 2 := by positivity
    have h5 : ‖((x : sector d L 1) : L2 d L 1)‖ = ‖(x : sector d L 1)‖ := rfl
    rw [h5] at h2
    linarith
  have hmem : ((-M : ℝ) : ℂ) ∈ K.continuousResolventSet :=
    hsa.ofReal_mem_continuousResolventSet_of_lt hlow (neg_lt_sub_iff_lt_add.2 (by linarith))
  set R := -K.resolvent ((-M : ℝ) : ℂ) with hR
  have hgr (h : sector d L 1) : (R h, h - (M : ℂ) • R h) ∈ K.graph := by
    have h1 := LinearPMap.apply_resolvent hmem h
    have h2 := K.graph.neg_mem (LinearPMap.mem_graph K ⟨_, LinearPMap.resolvent_mem_domain hmem h⟩)
    rw [h1] at h2
    have e : ((-M : ℝ) : ℂ) • K.resolvent ((-M : ℝ) : ℂ) h = (M : ℂ) • R h := by
      change _ = (M : ℂ) • (-(K.resolvent ((-M : ℝ) : ℂ) h))
      rw [smul_neg, ← neg_smul]
      congr 1
      push_cast; rfl
    rw [e] at h2
    have e' : h - (M : ℂ) • R h = -((M : ℂ) • R h - h) := (neg_sub _ _).symm
    rw [e']
    exact h2
  refine ⟨R, ?_, fun h => ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
    obtain ⟨⟨x, hx⟩, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1 (hgr h)
    simp only at hx1 hx2
    have h1 := hlow ⟨x, hx⟩
    rw [hx2] at h1
    simp only at h1
    have hi : ⟪(M : ℂ) • R h, R h⟫_ℂ = (M : ℂ) * ⟪R h, R h⟫_ℂ := by
      refine (inner_smul_left (𝕜 := ℂ) (R h) (R h) (M : ℂ)).trans ?_
      rw [Complex.conj_ofReal]
    rw [hx1, inner_sub_left, hi, map_sub, inner_self_eq_norm_sq_to_K] at h1
    have h2 : RCLike.re ((M : ℂ) * ((‖R h‖ : ℝ) : ℂ) ^ 2) = M * ‖R h‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]; exact Complex.ofReal_re _
    have h2' : RCLike.re ((M : ℂ) * ((‖R h‖ : ℂ)) ^ 2) = M * ‖R h‖ ^ 2 := h2
    have h3 := (RCLike.re_le_norm ⟪h, R h⟫_ℂ).trans (norm_inner_le_norm _ _)
    have h4 : ‖R h‖ ^ 2 ≤ ‖h‖ * ‖R h‖ := by
      have h1' : (1 - M) * ‖R h‖ ^ 2 ≤ RCLike.re ⟪h, R h⟫_ℂ - M * ‖R h‖ ^ 2 := h1.trans_eq
        (congrArg _ h2')
      linarith
    rw [one_mul]
    rcases (norm_nonneg (R h)).eq_or_lt with h5 | h5
    · rw [← h5]; exact norm_nonneg _
    · rw [sq] at h4; exact le_of_mul_le_mul_right h4 h5
  · rw [← graph_localK hβ]; exact hgr h
  · obtain ⟨κ, b, lam, hb⟩ := exists_eigenbasis hβ (freeInteraction d) m 1
    refine ⟨κ, b, lam, fun a => ?_⟩
    obtain ⟨hk, h⟩ := hb a
    have h1 : 1 ≤ lam a + M := by
      have h2 := hlow ⟨b a, hk⟩
      rw [h, sector_inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K] at h2
      simp only [b.orthonormal.1 a] at h2
      have h3 : (1 - M) * 1 ^ 2 ≤ lam a := by simpa using h2
      linarith
    refine ⟨?_, h1, ?_⟩
    · rw [← graph_localK hβ]
      exact (LinearPMap.mem_graph_iff _).2 ⟨⟨b a, hk⟩, rfl, h⟩
    · have h2 := LinearPMap.resolvent_apply_of_apply_eq_smul hmem ⟨b a, hk⟩ h
      change -(K.resolvent ((-M : ℝ) : ℂ) (b a)) = _
      rw [h2, ← neg_smul]
      congr 1
      rw [← inv_neg]
      push_cast
      congr 1; ring

/-- The one-particle data in rescaled variables. -/
theorem exists_rescaled (hβ : 0 < βs) (m : Multipliers d 1 βs) {Cm : ℝ}
    (hC : ∀ᵐ x, |m.ζ x| ≤ Cm ∧ ‖m.ξ x‖ ≤ Cm ∧ |m.β x| ≤ Cm) (k : Mode d) {Γ : DensityMatrix d L}
    (hΓ : IsLocalGibbs hβ (freeInteraction d) (m.scale L) Γ) :
    ∃ A G : L2 d 1 1 →L[ℂ] L2 d 1 1, ‖A‖ ≤ 1 ∧
      (∀ h, ∃ D, IsMom (NYMomentum.A.planeBasis d 1 1)
          (fun i K => (momentum L (K 0 + k)).ofLp i) (A h) D ∧
        ∀ v Dv, IsMom (NYMomentum.A.planeBasis d 1 1)
          (fun i K => (momentum L (K 0 + k)).ofLp i) v Dv →
          oForm (opB m) (opX m) (opZ m) v (A h) Dv D + (shiftC d βs Cm : ℂ) * ⟪v, A h⟫_ℂ =
            ⟪v, h⟫_ℂ) ∧
      (∃ (κ : Type) (b : HilbertBasis κ ℂ (L2 d 1 1)) (z : κ → ℝ), ∀ a,
        z a ∈ Set.Icc (0 : ℝ) 1 ∧ A (b a) = (z a : ℂ) • b a ∧
          G (b a) = ((phiC (shiftC d βs Cm) (z a) : ℝ) : ℂ) • b a) ∧
      (⟪NYMomentum.A.planeBasis d 1 1 0, G (NYMomentum.A.planeBasis d 1 1 0)⟫_ℂ).re = Γ.N k := by
  obtain ⟨R, hR1, hR2, κ, b, lam, hb⟩ := exists_resolvent hβ (m.scale L) (scale_bound m hC)
  obtain ⟨γ, hγ⟩ := exists_oneParticle Γ
  set M := shiftC d βs Cm
  set U := modU d L k with hU
  set E : L2 d 1 1 ≃ₗᵢ[ℂ] sector d L 1 := U.trans (sectorOne d L).symm with hE
  have hEc (u : L2 d 1 1) : ((E u : sector d L 1) : L2 d L 1) = U u := by
    rw [← sectorOne_apply, hE, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hUE (y : sector d L 1) : U (E.symm y) = (y : L2 d L 1) := by
    rw [← hEc, LinearIsometryEquiv.apply_symm_apply]
  -- momentum in rescaled variables
  have hmom (u : L2 d 1 1) (D : Fin d → L2 d 1 1) :
      IsMom (NYMomentum.A.planeBasis d 1 1) (fun i K => (momentum L (K 0 + k)).ofLp i) u D ↔
        IsMomentum (U u) (fun (_ : Fin 1) i => U (D i)) := by
    constructor
    · intro h j i K
      have h1 := h i fun j => K j - k
      rw [← A.coeff_eq_inner, ← A.coeff_eq_inner, ← coeff_modU (L := L) k,
        ← coeff_modU (L := L) k u] at h1
      simp only [sub_add_cancel] at h1
      rw [Subsingleton.elim j 0]
      exact h1
    · intro h i K
      have h1 := h 0 i fun j => K j + k
      rw [coeff_modU, coeff_modU] at h1
      rw [← A.coeff_eq_inner, ← A.coeff_eq_inner]
      exact h1
  set Ec : L2 d 1 1 →L[ℂ] sector d L 1 := E.toContinuousLinearEquiv.toContinuousLinearMap
  set Es : sector d L 1 →L[ℂ] L2 d 1 1 := E.symm.toContinuousLinearEquiv.toContinuousLinearMap
  set V : L2 d 1 1 →L[ℂ] B.H1 d L := oneV ∘L U.toContinuousLinearEquiv.toContinuousLinearMap with hV
  have hVa (u : L2 d 1 1) : V u = oneV (U u) := rfl
  refine ⟨Es ∘L R ∘L Ec, V.adjoint ∘L γ ∘L V, ?_, fun h => ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
    change ‖E.symm (R (E h))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, ← E.norm_map h]
    exact R.le_of_opNorm_le hR1 _
  · obtain ⟨D, hD, hw⟩ := hR2 (E h)
    change ∃ D, IsMom _ _ (E.symm (R (E h))) D ∧ ∀ v Dv, _ → oForm _ _ _ v (E.symm (R (E h))) Dv D +
      _ * ⟪v, E.symm (R (E h))⟫_ℂ = _
    refine ⟨fun i => U.symm (D 0 i), ?_, fun v Dv hv => ?_⟩
    · rw [hmom, hUE]
      intro j i K
      rw [Subsingleton.elim j 0]
      simp only [LinearIsometryEquiv.apply_symm_apply]
      exact hD 0 i K
    · have h1 := hw (E v) (fun _ i => U (Dv i)) (by rw [hEc]; exact (hmom v Dv).1 hv)
      rw [localForm_free_one, hEc] at h1
      rw [← oForm_modU (L := L) m k, ← hU, hUE]
      simp only [LinearIsometryEquiv.apply_symm_apply]
      refine (congrArg (· + _) h1).trans ?_
      rw [inner_sub_right, sector_inner_smul_right, LinearIsometryEquiv.inner_map_map]
      have h2 : ⟪v, E.symm (R (E h))⟫_ℂ = ⟪E v, R (E h)⟫_ℂ := by
        rw [← E.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      rw [h2, sub_add_cancel]
  · refine ⟨κ, HilbertBasis.ofRepr (E.trans b.repr), fun a => (lam a + M)⁻¹, fun a => ?_⟩
    obtain ⟨hb1, hb2, hb3⟩ := hb a
    have hc : HilbertBasis.ofRepr (E.trans b.repr) a = E.symm (b a) := by
      classical
      refine E.injective ?_
      rw [LinearIsometryEquiv.apply_symm_apply]
      refine b.repr.injective ?_
      rw [b.repr_self]
      exact (HilbertBasis.ofRepr (E.trans b.repr)).repr_self a
    have hpos : 0 < lam a + M := by linarith
    rw [hc]
    refine ⟨⟨by positivity, inv_le_one_of_one_le₀ hb2⟩, ?_, ?_⟩
    · change E.symm (R (E (E.symm (b a)))) = _
      rw [LinearIsometryEquiv.apply_symm_apply, hb3, map_smul]
    · refine ext_inner_left ℂ fun v => ?_
      change ⟪v, V.adjoint (γ (V _))⟫_ℂ = _
      rw [ContinuousLinearMap.adjoint_inner_right, hVa, hVa, hUE,
        oneParticle_eigenvector hβ _ hΓ hγ hb1, phiC_of_pos _ (by positivity), inv_inv,
        add_sub_cancel_right, inner_smul_right, inner_smul_right, inner_oneV,
        ← hUE (b a), LinearIsometryEquiv.inner_map_map]
  · rw [N_eq_re_inner hγ k]
    change (⟪_, V.adjoint (γ (V _))⟫_ℂ).re = _
    rw [ContinuousLinearMap.adjoint_inner_right, hVa, hU, modU_planeBasis, oneV_planeBasis]
    simp

end NYMomentum.I

end
