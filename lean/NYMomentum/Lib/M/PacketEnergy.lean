module

public import NYMomentum.Lib.M.PacketDet
public import NYMomentum.Lib.M.Variational

/-!
# The energy of a determinant of packets (2395-2410)

For multipliers with `ζ = ξ = 0` and `β` constant on each packet the form of the determinant is at most
`(½ K ∑ₐ bₐ ℓₐ⁻² + v) ‖Ψ‖²`, where `v` bounds the potential on the support of the determinant.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- Expectation of a multiplication operator. -/
theorem re_inner_mulOp {a : Config d L n → ℝ} (h : C.BddMeas a) (f : L2 d L n) :
    (⟪f, C.mulOp a f⟫_ℂ).re = ∫ X, a X * ‖f X‖ ^ 2 := by
  rw [C.inner_mulOp h, ← RCLike.re_eq_complex_re, ← integral_re (C.integrable_mulOp h f f)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  exact_mod_cast Complex.ofReal_re _

theorem integrable_mulOp_sq {a : Config d L n → ℝ} (h : C.BddMeas a) (f : L2 d L n) :
    Integrable fun X => a X * ‖f X‖ ^ 2 := by
  refine (C.integrable_mulOp h f f).re.congr (Eventually.of_forall fun X => ?_)
  simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  exact_mod_cast Complex.ofReal_re _

theorem norm_sq_eq_integral (f : L2 d L n) : ‖f‖ ^ 2 = ∫ X, ‖f X‖ ^ 2 := by
  have h : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := by rw [inner_self_eq_norm_sq]
  rw [h, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f X)

/-- The kinetic constant of the packets. -/
noncomputable def packK (d : ℕ) : ℝ := ∑ i, chiB d i / chiA d

theorem packK_nonneg : 0 ≤ packK d :=
  Finset.sum_nonneg fun i _ => div_nonneg (chiB_nonneg i) chiA_pos.le

/-- **The determinant of packets as a trial state.** -/
theorem exists_packet_state (W : Interaction d R) (m : Multipliers d L βs) (hζ : m.ζ = 0)
    (hξ : m.ξ = 0) {ℓ : Fin n → ℝ} (hℓ : ∀ l, 0 < ℓ l) (hL : ∀ l, ℓ l < 2 * L)
    {c : Fin n → Torus d L} (hs : Sep ℓ c) (b : Fin n → ℝ)
    (hb : ∀ a (x : Torus d L), ‖rep (x - c a)‖ ≤ ℓ a / 4 → m.β x = b a) {v : ℝ}
    (hv : ∀ (σ : Equiv.Perm (Fin n)) (X : Config d L n), Near (ℓ ∘ σ) (c ∘ σ) X →
      C.symV W m X ≤ v) :
    ∃ ψ : sector d L n, ψ ≠ 0 ∧ ∃ D, IsMomentum (ψ : L2 d L n) D ∧
      (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) D D).re ≤
        (1 / 2 * (packK d * ∑ a, b a * (ℓ a)⁻¹ ^ 2) + v) * ‖ψ‖ ^ 2 := by
  have hT := detPk_mem_test hℓ hL c
  obtain ⟨u, hu⟩ := G.exists_l2_of_continuous (G.continuous_of_mem_test hT)
  obtain ⟨D, hD, hDe⟩ := G.exists_isMomentum_of_test hT hu
  have hmem : u ∈ sector d L n := by
    rw [A.mem_sector_iff]
    intro σ
    refine Lp.ext ?_
    have h1 := (measurePreserving_perm (d := d) (L := L) σ).quasiMeasurePreserving.ae_eq_comp hu
    filter_upwards [A.coeFn_permOp σ u, h1, hu, Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) u]
      with X e1 e2 e3 e4
    rw [e1, e4, Pi.smul_apply, e3, smul_eq_mul]
    refine e2.trans ?_
    change ((detPk ℓ c (X ∘ σ) : ℝ) : ℂ) = _
    rw [detPk_comp, sg]
    push_cast; rfl
  set P : ℝ := ∏ l, ∫ x : Torus d L, pk (ℓ l) x ^ 2 with hP
  have hP0 : 0 < P := Finset.prod_pos fun l _ => by
    rw [integral_pk_sq (hℓ l) (hL l)]
    exact mul_pos (pow_pos (hℓ l) d) chiA_pos
  have hPσ (σ : Equiv.Perm (Fin n)) : ∏ l, ∫ x : Torus d L, pk ((ℓ ∘ σ) l) x ^ 2 = P :=
    Equiv.prod_comp σ fun l => ∫ x : Torus d L, pk (ℓ l) x ^ 2
  have hns (X : Config d L n) : ‖((detPk ℓ c X : ℝ) : ℂ)‖ ^ 2 = detPk ℓ c X ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm : ‖u‖ ^ 2 = (n.factorial : ℝ) * P := by
    rw [norm_sq_eq_integral]
    have h1 : ∫ X, ‖u X‖ ^ 2 = ∫ X, ∑ σ : Equiv.Perm (Fin n), prodPk (ℓ ∘ σ) (c ∘ σ) X ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hu] with X hX
      rw [hX, hns, detPk_sq hℓ hs]
    rw [h1, integral_finsetSum _ fun (σ : Equiv.Perm (Fin n)) _ =>
      integrable_prodPk_sq (ℓ := ℓ ∘ σ) (fun l => hℓ (σ l)) (fun l => hL (σ l)) (c ∘ σ)]
    simp only [integral_prodPk_sq, hPσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow two_ne_zero] at hnorm
    have : 0 < (n.factorial : ℝ) * P := by positivity
    linarith
  -- kinetic energy
  have hkin (j : Fin n) (i : Fin d) : (⟪D j i, C.mulOp (C.symB m j) (D j i)⟫_ℂ).re =
      ∑ σ : Equiv.Perm (Fin n), b (σ j) * (ℓ (σ j))⁻¹ ^ 2 * (chiB d i / chiA d) * P := by
    rw [re_inner_mulOp (C.bddMeas_symB m j)]
    have h1 : ∫ X, C.symB m j X * ‖D j i X‖ ^ 2 = ∫ X, ∑ σ : Equiv.Perm (Fin n),
        b (σ j) * dprod (ℓ ∘ σ) (c ∘ σ) j i X ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hDe j i] with X hX
      rw [hX, dT_detPk hℓ hL, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, ddet_sq hℓ hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h0 : dprod (ℓ ∘ σ) (c ∘ σ) j i X = 0
      · rw [h0]; ring
      · have h2 := near_of_dprod (fun l => hℓ (σ l)) h0 j
        rw [C.symB, hb (σ j) (X j) h2]
    rw [h1, integral_finsetSum _ fun (σ : Equiv.Perm (Fin n)) _ =>
      (integrable_dprod_sq (ℓ := ℓ ∘ σ) (fun l => hℓ (σ l)) (fun l => hL (σ l)) (c ∘ σ) j i).const_mul _]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, integral_dprod_sq (ℓ := ℓ ∘ σ) (fun l => hℓ (σ l)) (fun l => hL (σ l)), hPσ]
    change b (σ j) * ((ℓ (σ j))⁻¹ ^ 2 * _ * P) = _
    ring
  have hkin' : ∑ j, ∑ i, (⟪D j i, C.mulOp (C.symB m j) (D j i)⟫_ℂ).re =
      packK d * (∑ a, b a * (ℓ a)⁻¹ ^ 2) * ‖u‖ ^ 2 := by
    simp only [hkin]
    have h1 (j : Fin n) : ∑ i, ∑ σ : Equiv.Perm (Fin n),
        b (σ j) * (ℓ (σ j))⁻¹ ^ 2 * (chiB d i / chiA d) * P =
        ∑ σ : Equiv.Perm (Fin n), packK d * P * (b (σ j) * (ℓ (σ j))⁻¹ ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [packK, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [h1]
    rw [Finset.sum_comm]
    have h2 (σ : Equiv.Perm (Fin n)) : ∑ j, packK d * P * (b (σ j) * (ℓ (σ j))⁻¹ ^ 2) =
        packK d * P * ∑ a, b a * (ℓ a)⁻¹ ^ 2 := by
      rw [← Finset.mul_sum, Equiv.sum_comp σ fun a => b a * (ℓ a)⁻¹ ^ 2]
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hnorm]; ring
  -- vanishing multipliers
  have hX0 (j : Fin n) (i : Fin d) : (⟪u, C.mulOp (C.symX m j i) (D j i)⟫_ℂ).re = 0 := by
    rw [C.inner_mulOp (C.bddMeas_symX m j i)]
    have h0 (X : Config d L n) : C.symX m j i X = 0 := by rw [C.symX, hξ]; rfl
    simp [h0]
  have hZ0 (j : Fin n) : (⟪u, C.mulOp (C.symZ m j) u⟫_ℂ).re = 0 := by
    rw [C.inner_mulOp (C.bddMeas_symZ m j)]
    have h0 (X : Config d L n) : C.symZ m j X = 0 := by rw [C.symZ, hζ]; rfl
    simp [h0]
  -- potential energy
  have hpot : (⟪u, C.mulOp (C.symV W m) u⟫_ℂ).re ≤ v * ‖u‖ ^ 2 := by
    rw [re_inner_mulOp (C.bddMeas_symV W m), norm_sq_eq_integral, ← integral_const_mul]
    have hint : Integrable (fun X => v * ‖u X‖ ^ 2) volume := by
      refine Integrable.const_mul ?_ v
      have h := integrable_mulOp_sq (C.bddMeas_of_bound (a := fun _ : Config d L n => (1 : ℝ))
        measurable_const (C := 1) (.of_forall fun _ => by simp)) u
      simpa using h
    refine integral_mono_ae (integrable_mulOp_sq (C.bddMeas_symV W m) u) hint ?_
    filter_upwards [hu] with X hX
    simp only [hX, hns]
    by_cases h0 : detPk ℓ c X = 0
    · rw [h0]; simp
    · obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      exact mul_le_mul_of_nonneg_right
        (hv σ X (near_of_prodPk (fun l => hℓ (σ l)) (right_ne_zero_of_mul hσ))) (sq_nonneg _)
  refine ⟨⟨u, hmem⟩, fun h => hu0 (congrArg Subtype.val h), D, hD, ?_⟩
  change (localForm W m u u D D).re ≤ _ * ‖u‖ ^ 2
  rw [C.re_localForm_self, hkin']
  simp only [hX0, hZ0, Finset.sum_const_zero, sub_zero]
  linarith

end NYMomentum.M

end
