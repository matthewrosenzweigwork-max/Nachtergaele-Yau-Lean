module

public import NYMomentum.Lib.I.SemiResolvent
public import NYMomentum.Defs.SymbolK

/-!
# The semiclassical limit of the occupation numbers

If `p_L → p` then `N_{p_L} → ∫ (1 + e^{k(X, p)})^{-1} dX`, for merely bounded measurable multipliers.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs : ℝ}

theorem mulOp_add {a b : Config d L n → ℝ} (ha : C.BddMeas a) (hb : C.BddMeas b)
    (hab : C.BddMeas fun X => a X + b X) (f : L2 d L n) :
    C.mulOp (fun X => a X + b X) f = C.mulOp a f + C.mulOp b f := by
  refine Lp.ext ?_
  filter_upwards [C.coeFn_mulOp ha f, C.coeFn_mulOp hb f, C.coeFn_mulOp hab f,
    Lp.coeFn_add (C.mulOp a f) (C.mulOp b f)] with X h1 h2 h3 h4
  rw [h3, h4, Pi.add_apply, h1, h2]
  push_cast; ring

theorem mulOp_mul {a b : Config d L n → ℝ} (ha : C.BddMeas a) (hb : C.BddMeas b)
    (hab : C.BddMeas fun X => a X * b X) (f : L2 d L n) :
    C.mulOp a (C.mulOp b f) = C.mulOp (fun X => a X * b X) f := by
  refine Lp.ext ?_
  filter_upwards [C.coeFn_mulOp ha (C.mulOp b f), C.coeFn_mulOp hb f, C.coeFn_mulOp hab f]
    with X h1 h2 h3
  rw [h1, h2, h3]
  push_cast; ring

theorem mulOp_smul {a : Config d L n → ℝ} (c : ℝ) (ha : C.BddMeas a)
    (hab : C.BddMeas fun X => c * a X) (f : L2 d L n) :
    C.mulOp (fun X => c * a X) f = (c : ℂ) • C.mulOp a f := by
  refine Lp.ext ?_
  filter_upwards [C.coeFn_mulOp ha f, C.coeFn_mulOp hab f, Lp.coeFn_smul (c : ℂ) (C.mulOp a f)]
    with X h1 h2 h3
  rw [h2, h3, Pi.smul_apply, h1, smul_eq_mul]
  push_cast; ring

theorem mulOp_inv {a b : Config d L n → ℝ} (ha : C.BddMeas a) (hb : C.BddMeas b)
    (hab : ∀ᵐ X, a X * b X = 1) (f : L2 d L n) : C.mulOp a (C.mulOp b f) = f := by
  refine Lp.ext ?_
  filter_upwards [C.coeFn_mulOp ha (C.mulOp b f), C.coeFn_mulOp hb f, hab] with X h1 h2 h3
  rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, h3, Complex.ofReal_one, one_mul]

theorem measurable_symbolK (m : Multipliers d 1 βs) (p : Space d) :
    Measurable fun X : Torus d 1 => symbolK m X p := by
  unfold symbolK
  exact (((m.meas.2.2.div_const 2).mul_const _).sub
    ((continuous_id.inner continuous_const).measurable.comp m.meas.2.1)).sub m.meas.1

theorem symbolK_lower (hd : 1 ≤ d) (hβ : 0 < βs) (m : Multipliers d 1 βs) {Cm : ℝ}
    (hC : ∀ᵐ x, |m.ζ x| ≤ Cm ∧ ‖m.ξ x‖ ≤ Cm ∧ |m.β x| ≤ Cm) (p : Space d) :
    ∀ᵐ X, 1 ≤ symbolK m X p + shiftC d βs Cm := by
  filter_upwards [hC, m.lower] with X h1 h2
  obtain ⟨a1, a2, -⟩ := h1
  have b1 : ⟪m.ξ X, p⟫_ℝ ≤ Cm * ‖p‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right a2 (norm_nonneg _))
  have b2 : βs / 2 * ‖p‖ ^ 2 ≤ m.β X / 2 * ‖p‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have b3 : βs / 2 * ‖p‖ ^ 2 - Cm * ‖p‖ + Cm ^ 2 / (2 * βs) = (βs * ‖p‖ - Cm) ^ 2 / (2 * βs) := by
    field_simp; ring
  have b4 : 0 ≤ (βs * ‖p‖ - Cm) ^ 2 / (2 * βs) := by positivity
  have b5 : Cm ^ 2 / (2 * βs) ≤ d * (Cm ^ 2 / βs) := by
    have h3 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h4 : 0 ≤ Cm ^ 2 / βs := by positivity
    have h5 : Cm ^ 2 / (2 * βs) = Cm ^ 2 / βs / 2 := by rw [div_div, mul_comm]
    rw [h5]; nlinarith
  have b6 := (abs_le.1 a1).2
  have b7 := le_abs_self Cm
  rw [symbolK, shiftC]
  linarith

theorem bddMeas_symbolK (m : Multipliers d 1 βs) (p : Space d) (M : ℝ) :
    C.BddMeas fun X : Config d 1 1 => symbolK m (X 0) p + M := by
  obtain ⟨Cm, hC⟩ := m.bdd
  refine C.bddMeas_of_bound (C := |Cm| / 2 * ‖p‖ ^ 2 + |Cm| * ‖p‖ + |Cm| + |M|)
    (((measurable_symbolK m p).comp (measurable_pi_apply 0)).add_const M) ?_
  filter_upwards [C.ae_eval hC (0 : Fin 1)] with X hX
  obtain ⟨a1, a2, a3⟩ := hX
  have hle := le_abs_self Cm
  have c1 : |m.β (X 0) / 2 * ‖p‖ ^ 2| ≤ |Cm| / 2 * ‖p‖ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ‖p‖), abs_two]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have c2 : |⟪m.ξ (X 0), p⟫_ℝ| ≤ |Cm| * ‖p‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (a2.trans hle) (norm_nonneg _))
  rw [symbolK]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add c1 c2)) (a1.trans hle))) le_rfl)

/-- The symbol as a combination of the multiplication operators. -/
theorem mulOp_symbolK (m : Multipliers d 1 βs) (p : Space d) (M : ℝ) (g : L2 d 1 1) :
    C.mulOp (fun X => symbolK m (X 0) p + M) g =
      (1 / 2 : ℂ) • ∑ i, ((p.ofLp i : ℂ) ^ 2) • opB m g - ∑ i, (p.ofLp i : ℂ) • opX m i g +
        (M : ℂ) • g - opZ m g := by
  have hs := bddMeas_symbolK m p M
  refine ext_inner_left ℂ fun f => ?_
  rw [C.inner_mulOp hs, inner_sub_right, inner_add_right, inner_sub_right, inner_smul_right,
    inner_sum, inner_sum, inner_smul_right]
  simp only [inner_smul_right]
  have iB : ⟪f, opB m g⟫_ℂ = _ := C.inner_mulOp (C.bddMeas_symB m 0) f g
  have iZ : ⟪f, opZ m g⟫_ℂ = _ := C.inner_mulOp (C.bddMeas_symZ m 0) f g
  have iX (i : Fin d) : ⟪f, opX m i g⟫_ℂ = _ := C.inner_mulOp (C.bddMeas_symX m 0 i) f g
  have jB := C.integrable_mulOp (C.bddMeas_symB m 0) f g
  have jZ := C.integrable_mulOp (C.bddMeas_symZ m 0) f g
  have jX (i : Fin d) := C.integrable_mulOp (C.bddMeas_symX m 0 i) f g
  have h1 : C.BddMeas fun _ : Config d 1 1 => (1 : ℝ) :=
    C.bddMeas_of_bound measurable_const (.of_forall fun _ => le_rfl)
  have j1 := C.integrable_mulOp h1 f g
  have i1 : ⟪f, g⟫_ℂ = ∫ X, ((1 : ℝ) : ℂ) * (conj (f X) * g X) := by
    rw [← C.inner_mulOp h1, mulOp_const, Complex.ofReal_one, one_smul]
  rw [iB, iZ, i1]
  simp only [iX]
  simp only [← integral_const_mul]
  set w : Config d 1 1 → ℂ := fun X => conj (f X) * g X
  have k1 : Integrable (fun X => (1 / 2 : ℂ) * ∑ i, (p.ofLp i : ℂ) ^ 2 * ((C.symB m 0 X : ℂ) * w X)) :=
    (integrable_finsetSum _ fun i _ => jB.const_mul _).const_mul _
  have k2 : Integrable (fun X => ∑ i, (p.ofLp i : ℂ) * ((C.symX m 0 i X : ℂ) * w X)) :=
    integrable_finsetSum _ fun i _ => (jX i).const_mul _
  have k3 : Integrable (fun X => (1 / 2 : ℂ) * ∑ i, (p.ofLp i : ℂ) ^ 2 * ((C.symB m 0 X : ℂ) * w X) -
      ∑ i, (p.ofLp i : ℂ) * ((C.symX m 0 i X : ℂ) * w X)) := k1.sub k2
  have k4 : Integrable (fun X => (M : ℂ) * (((1 : ℝ) : ℂ) * w X)) := j1.const_mul _
  have k5 : Integrable (fun X => (1 / 2 : ℂ) * ∑ i, (p.ofLp i : ℂ) ^ 2 * ((C.symB m 0 X : ℂ) * w X) -
      ∑ i, (p.ofLp i : ℂ) * ((C.symX m 0 i X : ℂ) * w X) + (M : ℂ) * (((1 : ℝ) : ℂ) * w X)) := k3.add k4
  rw [← integral_finsetSum _ fun i _ => jB.const_mul _,
    ← integral_finsetSum _ fun i _ => (jX i).const_mul _, ← integral_const_mul,
    ← integral_sub k1 k2, ← integral_add k3 k4, ← integral_sub k5 jZ]
  refine integral_congr_ae (.of_forall fun X => ?_)
  change _ * w X = _ - _ * w X
  have e1 : symbolK m (X 0) p = (1 / 2) * ∑ i, p.ofLp i ^ 2 * C.symB m 0 X -
      ∑ i, p.ofLp i * C.symX m 0 i X - C.symZ m 0 X := by
    rw [symbolK, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, ← Finset.sum_mul]
    congr 1
    congr 1
    change m.β (X 0) / 2 * _ = 1 / 2 * (_ * m.β (X 0)); ring
  have e2 : ∑ i, (p.ofLp i : ℂ) ^ 2 * ((C.symB m 0 X : ℂ) * w X) =
      (∑ i, (p.ofLp i : ℂ) ^ 2 * (C.symB m 0 X : ℂ)) * w X := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, (p.ofLp i : ℂ) * ((C.symX m 0 i X : ℂ) * w X) =
      (∑ i, (p.ofLp i : ℂ) * (C.symX m 0 i X : ℂ)) * w X := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, e3]
  push_cast
  ring

theorem tendsto_N (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hd : 1 ≤ d) (hL : Tendsto Ls atTop atTop)
    (hβ : 0 < βs) (m : Multipliers d 1 βs) (Γ : ∀ j, DensityMatrix d (Ls j))
    (hΓ : ∀ j, IsLocalGibbs hβ (freeInteraction d) (m.scale (Ls j)) (Γ j)) (k : ℕ → Mode d)
    {p : Space d} (hk : Tendsto (fun j => momentum (Ls j) (k j)) atTop (𝓝 p)) :
    Tendsto (fun j => (Γ j).N (k j)) atTop
      (𝓝 (∫ X : Torus d 1, 1 / (1 + Real.exp (symbolK m X p)))) := by
  obtain ⟨Cm, hC⟩ := m.bdd
  choose A G hA hweak hdiag hN using fun j => exists_rescaled hβ m hC (k j) (hΓ j)
  set M := shiftC d βs Cm with hM
  set τ : Torus d 1 → ℝ := fun X => (symbolK m X p + M)⁻¹ with hτ
  have hτm : Measurable τ := ((measurable_symbolK m p).add_const M).inv
  have hlow := symbolK_lower hd hβ m hC p
  have hτ1 : ∀ᵐ X, τ X ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hlow] with X hX
    exact ⟨inv_nonneg.2 (zero_le_one.trans hX), inv_le_one_of_one_le₀ hX⟩
  have hbτ (r : ℕ) : C.BddMeas fun X : Config d 1 1 => τ (X 0) ^ r := by
    refine C.bddMeas_of_bound (C := 1) ((hτm.comp (measurable_pi_apply 0)).pow_const r) ?_
    filter_upwards [C.ae_eval hτ1 (0 : Fin 1)] with X hX
    rw [abs_pow, abs_of_nonneg hX.1]
    exact pow_le_one₀ hX.1 hX.2
  have hbτ1 : C.BddMeas fun X : Config d 1 1 => τ (X 0) := by simpa using hbτ 1
  have hs := bddMeas_symbolK m p M
  set T : L2 d 1 1 →L[ℂ] L2 d 1 1 := C.mulOp fun X => τ (X 0) with hT
  set S : L2 d 1 1 →L[ℂ] L2 d 1 1 := C.mulOp fun X => symbolK m (X 0) p + M with hS
  set e := NYMomentum.A.planeBasis d 1 1
  -- the momenta converge
  have hq (i : Fin d) (K : Fin 1 → Mode d) :
      Tendsto (fun j => (momentum (Ls j) (K 0 + k j)).ofLp i) atTop (𝓝 (p.ofLp i)) := by
    have h1 : Tendsto (fun j => (momentum (Ls j) (k j)).ofLp i) atTop (𝓝 (p.ofLp i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto p).comp hk
    have h2 : Tendsto (fun j => 2 * Real.pi / Ls j * (K 0 i : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := 2 * Real.pi)).div_atTop hL
      simpa using this.mul_const (K 0 i : ℝ)
    have h3 := h2.add h1
    rw [zero_add] at h3
    refine h3.congr fun j => ?_
    change _ + 2 * Real.pi / Ls j * (k j i : ℝ) = 2 * Real.pi / Ls j * (((K 0 + k j) i : ℤ) : ℝ)
    rw [Pi.add_apply]; push_cast; ring
  have hstrong : ∀ u, Tendsto (fun j => A j u) atTop (𝓝 (T u)) := by
    refine tendsto_resolvent e (q := fun j i K => (momentum (Ls j) (K 0 + k j)).ofLp i) hq
      (B := opB m) (Z := opZ m) (X := opX m) (C := M) (c := min 1 (βs / 4)) (by positivity) hA
      hweak (fun j u D _ => ?_) (S := S) (fun g => mulOp_symbolK m p M g) (fun g => ?_) fun g => ?_
    · refine le_trans ?_ (oForm_coercive hβ m hC u D)
      rw [mul_add]
      refine add_le_add ?_ ?_
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq (one_mul _)
      · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    · refine mulOp_inv hbτ1 hs ?_ g
      filter_upwards [C.ae_eval hlow (0 : Fin 1)] with X hX
      exact inv_mul_cancel₀ (by linarith)
    · refine mulOp_inv hs hbτ1 ?_ g
      filter_upwards [C.ae_eval hlow (0 : Fin 1)] with X hX
      exact mul_inv_cancel₀ (by linarith)
  have hpow (r : ℕ) (u : L2 d 1 1) : (T ^ r) u = C.mulOp (fun X => τ (X 0) ^ r) u := by
    induction r with
    | zero => simp only [pow_zero]; rw [mulOp_const, Complex.ofReal_one, one_smul]; rfl
    | succ r ih =>
      rw [pow_succ_apply, ih, hT]
      have h1 := hbτ (r + 1)
      simp only [pow_succ'] at h1 ⊢
      exact mulOp_mul hbτ1 (hbτ r) h1 u
  have he0 : ((e 0 : L2 d 1 1) : Config d 1 1 → ℂ) =ᵐ[volume] fun _ => 1 := by
    filter_upwards [NYMomentum.A.coeFn_planeBasis (d := d) (L := 1) (n := 1) 0] with X hX
    rw [hX]
    simp [planeWave]
  have hmom (r : ℕ) : ⟪e 0, (T ^ r) (e 0)⟫_ℂ = ((∫ X, τ X ^ r : ℝ) : ℂ) := by
    rw [hpow, C.inner_mulOp (hbτ r)]
    have h1 : ∫ X, ((τ (X 0) ^ r : ℝ) : ℂ) * (conj ((e 0 : L2 d 1 1) X) * (e 0 : L2 d 1 1) X) =
        ∫ X : Config d 1 1, ((τ (X 0) ^ r : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [he0] with X hX
      rw [hX, map_one, mul_one, mul_one]
    have h2 : Measurable fun X : Config d 1 1 => ((τ (X 0) ^ r : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp ((hτm.comp (measurable_pi_apply 0)).pow_const r)
    rw [h1, integral_config_one h2.aestronglyMeasurable, integral_complex_ofReal]
  have : IsProbabilityMeasure (volume : Measure (Torus d 1)) := ⟨by
    rw [volume_pi, Measure.pi_univ]; simp⟩
  have hfin := tendsto_inner_functional hA hstrong (continuous_phiC M).continuousOn hdiag hτm hτ1
    ((measurable_phiC M).comp hτm).aestronglyMeasurable (e := e 0) (e.orthonormal.1 0) hmom
  have hint : ∫ X, phiC M (τ X) = ∫ X : Torus d 1, 1 / (1 + Real.exp (symbolK m X p)) := by
    refine integral_congr_ae ?_
    filter_upwards [hlow] with X hX
    have h0 : 0 < τ X := inv_pos.2 (by linarith)
    rw [phiC_of_pos M h0, hτ]
    simp only [inv_inv, add_sub_cancel_right]
  rw [hint] at hfin
  exact hfin.congr hN

end NYMomentum.I

end
