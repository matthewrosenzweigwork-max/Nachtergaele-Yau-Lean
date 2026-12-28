module

public import NYMomentum.Defs.IsPartition
public import NYMomentum.Lib.L.Peierls
public import NYMomentum.Lib.M.PacketEnergy

/-!
# Convexity of the logarithm of the partition function

`log Z_L(λ)` is convex in the multipliers `λ`. For the eigenbasis of the exponent at the intermediate
point the eigenvalues are convex combinations of the expectations at the end points; Peierls'
inequality and the inequality between arithmetic and geometric means give the bound. The commutation
of `𝒩`, `P_tot` and `H` is not used.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- The form for constant multipliers is linear in `β`, `β α`, `β μ`. -/
theorem re_localForm_const (W : Interaction d R) (β μ : ℝ) (α : Space d) (f : L2 d L n)
    (D : Fin n → Fin d → L2 d L n) :
    (localForm W (I.constM L β μ α) f f D D).re =
      β * (1 / 2 * ∑ j, ∑ i, (⟪D j i, D j i⟫_ℂ).re + ∫ X, pairPotential W X * ‖f X‖ ^ 2)
      - ∑ i, β * α.ofLp i * ∑ j, (⟪f, D j i⟫_ℂ).re - β * μ * (n * (⟪f, f⟫_ℂ).re) := by
  have eB (j : Fin n) (i : Fin d) :
      (⟪D j i, C.mulOp (C.symB (I.constM L β μ α) j) (D j i)⟫_ℂ).re = β * (⟪D j i, D j i⟫_ℂ).re := by
    rw [show C.mulOp (C.symB (I.constM L β μ α) j) (D j i) = (β : ℂ) • D j i from I.mulOp_const β _,
      inner_smul_right, Complex.re_ofReal_mul]
  have eZ (j : Fin n) :
      (⟪f, C.mulOp (C.symZ (I.constM L β μ α) j) f⟫_ℂ).re = β * μ * (⟪f, f⟫_ℂ).re := by
    rw [show C.mulOp (C.symZ (I.constM L β μ α) j) f = ((β * μ : ℝ) : ℂ) • f from
      I.mulOp_const (β * μ) _, inner_smul_right, Complex.re_ofReal_mul]
  have eX (j : Fin n) (i : Fin d) :
      (⟪f, C.mulOp (C.symX (I.constM L β μ α) j i) (D j i)⟫_ℂ).re =
        β * α.ofLp i * (⟪f, D j i⟫_ℂ).re := by
    rw [show C.mulOp (C.symX (I.constM L β μ α) j i) (D j i) = ((β * α.ofLp i : ℝ) : ℂ) • D j i from
      I.mulOp_const (β * α.ofLp i) _, inner_smul_right, Complex.re_ofReal_mul]
  have eV : (⟪f, C.mulOp (C.symV W (I.constM L β μ α)) f⟫_ℂ).re =
      β * ∫ X, pairPotential W X * ‖f X‖ ^ 2 := by
    rw [re_inner_mulOp (C.bddMeas_symV W _), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun X => ?_)
    simp only [NYMomentum.L.symV_constM, mul_assoc]
  have sX : ∑ j, ∑ i, β * α.ofLp i * (⟪f, D j i⟫_ℂ).re =
      ∑ i, β * α.ofLp i * ∑ j, (⟪f, D j i⟫_ℂ).re := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [C.re_localForm_self]
  simp only [eB, eZ, eX, eV, sX]
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Peierls' inequality for an orthonormal basis of a sector. -/
theorem tsum_exp_form_le (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs)
    {B : sector d L n →L[ℂ] sector d L n}
    (hB : IsNegExp (localK W m n) (isSelfAdjoint_localK hβ W m n) B) {κ : Type}
    (c : HilbertBasis κ ℂ (sector d L n)) (D : κ → Fin n → Fin d → L2 d L n)
    (hD : ∀ k, IsMomentum (c k : L2 d L n) (D k)) :
    ∑' k, ENNReal.ofReal (Real.exp
      (-(localForm W m (c k : L2 d L n) (c k : L2 d L n) (D k) (D k)).re)) ≤ B.positiveTrace := by
  obtain ⟨κ', b, lam, C₀, hb, hlow, -, -⟩ := exists_eigenbasis_localK hβ W m n
    (isSelfAdjoint_localK hβ W m n)
  have hb' (k : κ') : (b k, (lam k : ℂ) • b k) ∈ (localK W m n).graph := by
    obtain ⟨hk, h⟩ := hb k
    rw [← h]; exact LinearPMap.mem_graph (localK W m n) ⟨b k, hk⟩
  rw [C.positiveTrace_isNegExp _ hlow hB b lam hb]
  refine (tsum_le_tsum fun k => NYMomentum.L.exp_neg_form_le hβ W m b lam hb' (c k)
    (c.orthonormal.1 k) (hD k)).trans ?_
  rw [_root_.tsum_comm]
  refine tsum_le_tsum fun k => ?_
  rw [ENNReal.tsum_mul_right]
  have h1 := c.hasSum_norm_inner_sq (b k)
  rw [b.orthonormal.1 k, one_pow] at h1
  have h2 : ∑' j, ENNReal.ofReal (‖⟪b k, c j⟫_ℂ‖ ^ 2) = 1 := by
    simp only [norm_inner_symm (b k)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h1.summable, h1.tsum_eq,
      ENNReal.ofReal_one]
  rw [h2, one_mul]

/-- The partition function in terms of the form operators. -/
theorem isPartition_iff (W : Interaction 3 R) (l0 : ℝ) (l : Space 3) {l4 : ℝ} (h4 : 0 < l4) (Z : ℝ) :
    IsPartition W L l0 l h4 Z ↔ ∃ B : ∀ n, sector 3 L n →L[ℂ] sector 3 L n,
      (∀ n, IsNegExp (localK W (I.constM L l4 (l0 / l4) (l4⁻¹ • l)) n)
        (isSelfAdjoint_localK h4 W _ n) (B n)) ∧
      ∑' n, (B n).positiveTrace = ENNReal.ofReal Z ∧ 0 < Z :=
  exists_congr fun _ => and_congr_left fun _ => forall_congr' fun n =>
    NYMomentum.L.isNegExp_congr (NYMomentum.L.homK_eq_localK_apply W h4 _ _ n) _ _ _

/-- Weighted arithmetic and geometric means for exponentials. -/
theorem exp_convex_le {t a b x y : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-(t * a + (1 - t) * b)) ≤ Real.exp (t * x + (1 - t) * y) *
      (t * (Real.exp (-x) * Real.exp (-a)) + (1 - t) * (Real.exp (-y) * Real.exp (-b))) := by
  have h := convexOn_exp.2 (Set.mem_univ (-x + -a)) (Set.mem_univ (-y + -b)) ht
    (sub_nonneg.2 ht1) (by ring)
  simp only [smul_eq_mul] at h
  rw [← Real.exp_add, ← Real.exp_add]
  calc _ = Real.exp (t * x + (1 - t) * y) * Real.exp (t * (-x + -a) + (1 - t) * (-y + -b)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- **Convexity of the logarithm of the partition function.** -/
theorem log_partition_convex (W : Interaction 3 R) {l l' : ℝ × Space 3 × ℝ} (h4 : 0 < l.2.2)
    (h4' : 0 < l'.2.2) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {m : ℝ × Space 3 × ℝ}
    (hm : m = t • l + (1 - t) • l') (h4m : 0 < m.2.2) {Z Z' Zm : ℝ}
    (hZ : IsPartition W L l.1 l.2.1 h4 Z) (hZ' : IsPartition W L l'.1 l'.2.1 h4' Z')
    (hZm : IsPartition W L m.1 m.2.1 h4m Zm) :
    Real.log Zm ≤ t * Real.log Z + (1 - t) * Real.log Z' := by
  rw [isPartition_iff] at hZ hZ' hZm
  obtain ⟨B, hB, hBs, hZ0⟩ := hZ
  obtain ⟨B', hB', hBs', hZ0'⟩ := hZ'
  obtain ⟨Bm, hBm, hBms, hZ0m⟩ := hZm
  set K := I.constM L l.2.2 (l.1 / l.2.2) (l.2.2⁻¹ • l.2.1) with hK
  set K' := I.constM L l'.2.2 (l'.1 / l'.2.2) (l'.2.2⁻¹ • l'.2.1) with hK'
  set Km := I.constM L m.2.2 (m.1 / m.2.2) (m.2.2⁻¹ • m.2.1) with hKm
  set G : ℝ := Real.exp (t * Real.log Z + (1 - t) * Real.log Z') with hG
  have hsec (n : ℕ) : (Bm n).positiveTrace ≤ ENNReal.ofReal G *
      (ENNReal.ofReal t * (ENNReal.ofReal Z⁻¹ * (B n).positiveTrace) +
        ENNReal.ofReal (1 - t) * (ENNReal.ofReal Z'⁻¹ * (B' n).positiveTrace)) := by
    obtain ⟨κ, b, lam, C₀, hb, hlow, -, -⟩ := exists_eigenbasis_localK h4m W Km n
      (isSelfAdjoint_localK h4m W Km n)
    have hb' (k : κ) : ∃ D : Fin n → Fin 3 → L2 3 L n, IsMomentum (b k : L2 3 L n) D ∧
        (localForm W Km (b k : L2 3 L n) (b k : L2 3 L n) D D).re = lam k := by
      obtain ⟨hk, h⟩ := hb k
      have h1 : (b k, (lam k : ℂ) • b k) ∈ (localK W Km n).graph := by
        rw [← h]; exact LinearPMap.mem_graph (localK W Km n) ⟨b k, hk⟩
      rw [graph_localK h4m] at h1
      obtain ⟨D, hD, h2⟩ := h1
      refine ⟨D, hD, ?_⟩
      have h3 : localForm W Km (b k : L2 3 L n) (b k : L2 3 L n) D D = ⟪b k, (lam k : ℂ) • b k⟫_ℂ :=
        h2 (b k) D hD
      rw [h3, inner_smul_r, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
      simp
    choose D hD hform using hb'
    have e (l : ℝ × Space 3 × ℝ) (h : 0 < l.2.2) (k : κ) :
        (localForm W (I.constM L l.2.2 (l.1 / l.2.2) (l.2.2⁻¹ • l.2.1)) (b k : L2 3 L n)
          (b k : L2 3 L n) (D k) (D k)).re =
        l.2.2 * (1 / 2 * ∑ j, ∑ i, (⟪D k j i, D k j i⟫_ℂ).re +
          ∫ X, pairPotential W X * ‖(b k : L2 3 L n) X‖ ^ 2)
          - ∑ i, l.2.1.ofLp i * ∑ j, (⟪(b k : L2 3 L n), D k j i⟫_ℂ).re
          - l.1 * (n * (⟪(b k : L2 3 L n), (b k : L2 3 L n)⟫_ℂ).re) := by
      rw [re_localForm_const, mul_div_cancel₀ _ h.ne']
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h.ne']
    have haff (k : κ) : lam k =
        t * (localForm W K (b k : L2 3 L n) (b k : L2 3 L n) (D k) (D k)).re +
        (1 - t) * (localForm W K' (b k : L2 3 L n) (b k : L2 3 L n) (D k) (D k)).re := by
      rw [← hform k, hKm, hK, hK', e m h4m k, e l h4 k, e l' h4' k, hm]
      have hs : ∑ i, (t • l + (1 - t) • l').2.1.ofLp i *
          ∑ j, (⟪(b k : L2 3 L n), D k j i⟫_ℂ).re =
          t * ∑ i, l.2.1.ofLp i * ∑ j, (⟪(b k : L2 3 L n), D k j i⟫_ℂ).re +
          (1 - t) * ∑ i, l'.2.1.ofLp i * ∑ j, (⟪(b k : L2 3 L n), D k j i⟫_ℂ).re := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hs]
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      ring
    have h1 := tsum_exp_form_le h4 W K (hB n) b D hD
    have h2 := tsum_exp_form_le h4' W K' (hB' n) b D hD
    rw [C.positiveTrace_isNegExp _ hlow (hBm n) b lam hb]
    have h3 (k : κ) : ENNReal.ofReal (Real.exp (-lam k)) ≤ ENNReal.ofReal G *
        (ENNReal.ofReal t * (ENNReal.ofReal Z⁻¹ * ENNReal.ofReal (Real.exp
          (-(localForm W K (b k : L2 3 L n) (b k : L2 3 L n) (D k) (D k)).re))) +
        ENNReal.ofReal (1 - t) * (ENNReal.ofReal Z'⁻¹ * ENNReal.ofReal (Real.exp
          (-(localForm W K' (b k : L2 3 L n) (b k : L2 3 L n) (D k) (D k)).re)))) := by
      have h4 := exp_convex_le (a := (localForm W K (b k : L2 3 L n) (b k : L2 3 L n) (D k) (D k)).re)
        (b := (localForm W K' (b k : L2 3 L n) (b k : L2 3 L n) (D k) (D k)).re)
        (x := Real.log Z) (y := Real.log Z') ht ht1
      rw [← haff k, Real.exp_neg (Real.log Z), Real.exp_neg (Real.log Z'), Real.exp_log hZ0,
        Real.exp_log hZ0'] at h4
      have ht2 := sub_nonneg.2 ht1
      have hz := (inv_pos.2 hZ0).le
      have hz' := (inv_pos.2 hZ0').le
      refine (ENNReal.ofReal_le_ofReal h4).trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul ht, ENNReal.ofReal_mul hz, ENNReal.ofReal_mul ht2, ENNReal.ofReal_mul hz']
    refine (tsum_le_tsum h3).trans ?_
    rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    gcongr
  have hfin : ENNReal.ofReal Zm ≤ ENNReal.ofReal G := by
    rw [← hBms]
    refine (tsum_le_tsum hsec).trans_eq ?_
    rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hBs, hBs',
      ← ENNReal.ofReal_mul (inv_pos.2 hZ0).le, ← ENNReal.ofReal_mul (inv_pos.2 hZ0').le,
      inv_mul_cancel₀ hZ0.ne', inv_mul_cancel₀ hZ0'.ne', ENNReal.ofReal_one, mul_one, mul_one,
      ← ENNReal.ofReal_add ht (sub_nonneg.2 ht1), add_sub_cancel, ENNReal.ofReal_one, mul_one]
  rw [Real.log_le_iff_le_exp hZ0m]
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hfin

end NYMomentum.M

end
