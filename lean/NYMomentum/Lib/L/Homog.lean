module

public import NYMomentum.Defs.IsCanonical
public import NYMomentum.Defs.IsLocalGibbs
public import NYMomentum.Defs.MultipliersScale
public import NYMomentum.Lib.C.FormBounds
public import NYMomentum.Lib.I.ConstMult
public import NYMomentum.Lib.J.Stable
public import NYMomentum.Lib.L.Basic

/-!
# Homogeneous exponents are local ones with constant multipliers (tex 1953-1980)

`β (H - α·P - μ 𝒩)` is the form operator with constant multipliers, for every interaction. For a stable
interaction it is bounded below by `β (T/2 - C 𝒩)`, (e:Klow).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.L

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- The kinetic energy as a convergent series. -/
theorem hasSum_kin {ψ : L2 d L n} {D : Fin n → Fin d → L2 d L n} (h : IsMomentum ψ D) :
    HasSum (fun K => C.sqMom L K * ‖coeff ψ K‖ ^ 2) (∑ j, ∑ i, ‖D j i‖ ^ 2) := by
  have h1 : HasSum (fun K => ∑ j, ∑ i, ‖coeff (D j i) K‖ ^ 2) (∑ j, ∑ i, ‖D j i‖ ^ 2) :=
    hasSum_sum fun j _ => hasSum_sum fun i _ => C.hasSum_norm_coeff_sq (D j i)
  refine h1.congr_fun fun K => ?_
  rw [C.sqMom, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h j i K, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `⟨ψ, T_n ψ⟩` in terms of the momenta of `ψ`. -/
theorem kin_eq {ψ : L2 d L n} {D : Fin n → Fin d → L2 d L n} (h : IsMomentum ψ D) :
    kin ψ = 1 / 2 * ∑ j, ∑ i, ‖D j i‖ ^ 2 := by
  rw [kin, (hasSum_kin h).tsum_eq]

theorem kin_nonneg (ψ : L2 d L n) : 0 ≤ kin ψ :=
  mul_nonneg (by norm_num) (tsum_nonneg fun K => mul_nonneg (C.sqMom_nonneg K) (by positivity))

/-- One bound for all scaled multipliers. -/
theorem exists_bddBy_scale (m : Multipliers d 1 βs) :
    ∃ C₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], BddBy (m.scale L) C₀ := by
  obtain ⟨C₀, h⟩ := m.bdd
  exact ⟨C₀, fun L _ => C.quasiMeasurePreserving_scaleMap.ae h⟩

/-- The potential for constant multipliers. -/
theorem symV_constM (W : Interaction d R) (β μ : ℝ) (α : Space d) (X : Config d L n) :
    C.symV W (I.constM L β μ α) X = β * pairPotential W X := by
  rw [C.symV, pairPotential, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (β + β) / 2 * _ = _
  ring

theorem mulOp_symV_constM (W : Interaction d R) (β μ : ℝ) (α : Space d) (f : L2 d L n) :
    C.mulOp (C.symV W (I.constM L β μ α)) f = A.mulPot W β f := by
  refine Lp.ext ?_
  filter_upwards [C.coeFn_mulOp (C.bddMeas_symV W (I.constM L β μ α)) f, A.coeFn_mulPot W β f]
    with X h1 h2
  rw [h1, h2, symV_constM]

/-- The interaction term separated from the form. -/
theorem localForm_eq_free (W : Interaction d R) (m : Multipliers d L βs) (f g : L2 d L n)
    (Df Dg : Fin n → Fin d → L2 d L n) :
    localForm W m f g Df Dg =
      localForm (freeInteraction d) m f g Df Dg + ⟪f, C.mulOp (C.symV W m) g⟫_ℂ := by
  have h0 : ⟪f, C.mulOp (C.symV (freeInteraction d) m) g⟫_ℂ = 0 := by
    rw [C.inner_mulOp (C.bddMeas_symV _ m)]
    refine integral_eq_zero_of_ae (.of_forall fun X => ?_)
    have : C.symV (freeInteraction d) m X = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [I.periodic_free, mul_zero]
    simp [this]
  rw [C.localForm_eq, C.localForm_eq, h0, add_zero]

theorem mulPot_mem (W : Interaction d R) (s : ℝ) (u : sector d L n) :
    A.mulPot W s (u : L2 d L n) ∈ sector d L n := by
  rw [A.mem_sector_iff]
  intro σ
  rw [← A.mulPot_permOp, A.mem_sector_iff.1 u.2 σ, map_smul]

/-- `β (H - α·P - μ 𝒩)` is the form operator with constant multipliers. -/
theorem homK_eq_localK_apply (W : Interaction d R) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) (n : ℕ) :
    homK W L β μ α n = localK W (I.constM L β μ α) n := by
  refine (LinearPMap.eq_of_le_of_isSelfAdjoint (isSelfAdjoint_localK hβ _ _ n)
    (isSelfAdjoint_homK _ L hβ μ α n) (LinearPMap.le_of_le_graph fun x hx => ?_)).symm
  obtain ⟨u, v⟩ := x
  rw [graph_localK hβ] at hx
  obtain ⟨D, hD, h⟩ := hx
  have h1 : (u, v - ⟨A.mulPot W β (u : L2 d L n), mulPot_mem W β u⟩) ∈
      (localK (freeInteraction d) (I.constM L β μ α) n).graph := by
    rw [graph_localK hβ]
    refine ⟨D, hD, fun φ Dφ hφ => ?_⟩
    have h2 := h φ Dφ hφ
    rw [localForm_eq_free, mulOp_symV_constM] at h2
    rw [inner_sub_right, ← h2]
    exact (add_sub_cancel_right _ _).symm
  rw [← I.homK_eq_localK hβ, I.mem_graph_homK] at h1
  rw [graph_homK]
  intro K
  have h3 := h1 K
  rw [Submodule.coe_sub, C.coeff_sub, sub_eq_iff_eq_add] at h3
  rw [A.integral_pot_eq_coeff]
  exact h3

theorem homK_eq_localK (W : Interaction d R) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) :
    homK W L β μ α = localK W (I.constM L β μ α) :=
  funext fun n => homK_eq_localK_apply W hβ μ α n

/-- `e^{-A}` depends only on `A`. -/
theorem isNegExp_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A A' : H →ₗ.[ℂ] H} (h : A = A') (hA : IsSelfAdjoint A) (hA' : IsSelfAdjoint A') (B : H →L[ℂ] H) :
    IsNegExp A hA B ↔ IsNegExp A' hA' B := by
  subst h; exact Iff.rfl

theorem isGrandCanonical_homK_iff (W : Interaction d R) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d)
    (Γ : DensityMatrix d L) :
    IsGrandCanonical (homK W L β μ α) (isSelfAdjoint_homK W L hβ μ α) Γ ↔
      IsLocalGibbs hβ W (I.constM L β μ α) Γ :=
  exists_congr fun _ => and_congr_left fun _ => forall_congr' fun n =>
    isNegExp_congr (homK_eq_localK_apply W hβ μ α n) _ _ _

theorem isCanonical_homK_iff (W : Interaction d R) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d)
    (N : ℕ) (Γ : DensityMatrix d L) :
    IsCanonical (homK W L β μ α) (isSelfAdjoint_homK W L hβ μ α) N Γ ↔
      IsCanonical (localK W (I.constM L β μ α)) (isSelfAdjoint_localK hβ W _) N Γ :=
  exists_congr fun _ => and_congr_left fun _ =>
    isNegExp_congr (homK_eq_localK_apply W hβ μ α N) _ _ _

/-- Stability in finite volume, for every particle number. -/
theorem pairPotential_lower (W : Interaction d R) (hL : 2 * R < L) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) (X : Config d L n) :
    -B * n ≤ pairPotential W X := by
  by_cases hn : 2 ≤ n
  · exact J.stable_periodic W hL hS hn X
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    have h0 : pairPotential W X = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
      absurd (Subsingleton.elim i j) (Finset.mem_Ioi.1 hj).ne
    rw [h0]
    have : 0 ≤ B * n := by positivity
    linarith

/-- (e:Klow) for constant multipliers and a stable interaction. -/
theorem coercive_constM (W : Interaction d R) (hL : 2 * R < L) {B : ℝ}
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    (α : Space d) :
    Coercive W (I.constM L β μ α) (β / 2) (β * (|B| + |μ| + ‖α‖ ^ 2)) (fun _ _ => 0) := by
  intro n ψ D hD
  set f : L2 d L n := (ψ : L2 d L n) with hf
  have hS' : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -|B| * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j) := fun n hn x =>
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self B)) (Nat.cast_nonneg n)).trans (hS n hn x)
  have hV : -(β * |B| * n) * ‖f‖ ^ 2 ≤
      (⟪f, C.mulOp (C.symV W (I.constM L β μ α)) f⟫_ℂ).re := by
    refine C.mul_norm_sq_le_re_inner_mulOp (C.bddMeas_symV W _) (.of_forall fun X => ?_) f
    rw [symV_constM]
    nlinarith [pairPotential_lower W hL (abs_nonneg B) hS' X]
  have eB (j : Fin n) (i : Fin d) :
      (⟪D j i, C.mulOp (C.symB (I.constM L β μ α) j) (D j i)⟫_ℂ).re = β * ‖D j i‖ ^ 2 := by
    rw [show C.mulOp (C.symB (I.constM L β μ α) j) (D j i) = (β : ℂ) • D j i from I.mulOp_const β _,
      inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    norm_cast
  have eZ (j : Fin n) :
      (⟪f, C.mulOp (C.symZ (I.constM L β μ α) j) f⟫_ℂ).re = β * μ * ‖f‖ ^ 2 := by
    rw [show C.mulOp (C.symZ (I.constM L β μ α) j) f = ((β * μ : ℝ) : ℂ) • f from
      I.mulOp_const (β * μ) _, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    norm_cast
  have eX (j : Fin n) (i : Fin d) :
      (⟪f, C.mulOp (C.symX (I.constM L β μ α) j i) (D j i)⟫_ℂ).re ≤
        β / 4 * ‖D j i‖ ^ 2 + β * α.ofLp i ^ 2 * ‖f‖ ^ 2 := by
    rw [show C.mulOp (C.symX (I.constM L β μ α) j i) (D j i) = ((β * α.ofLp i : ℝ) : ℂ) • D j i from
      I.mulOp_const (β * α.ofLp i) _]
    refine (Complex.re_le_norm _).trans ?_
    rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hβ]
    have h1 : ‖⟪f, D j i⟫_ℂ‖ ≤ ‖f‖ * ‖D j i‖ := norm_inner_le_norm _ _
    have h2 : β * |α.ofLp i| * ‖⟪f, D j i⟫_ℂ‖ ≤ β * |α.ofLp i| * (‖f‖ * ‖D j i‖) := by gcongr
    have h3 : 0 ≤ β * (‖D j i‖ / 2 - |α.ofLp i| * ‖f‖) ^ 2 := by positivity
    have h4 : |α.ofLp i| ^ 2 = α.ofLp i ^ 2 := sq_abs _
    rw [← h4]
    nlinarith [h2, h3]
  have sX : ∑ j : Fin n, ∑ i, (⟪f, C.mulOp (C.symX (I.constM L β μ α) j i) (D j i)⟫_ℂ).re ≤
      β / 4 * ∑ j, ∑ i, ‖D j i‖ ^ 2 + β * ‖α‖ ^ 2 * n * ‖f‖ ^ 2 := by
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => eX j i).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, EuclideanSpace.real_norm_sq_eq]
    ring
  rw [C.re_localForm_self, kin_eq hD]
  simp only [eB, eZ, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, add_zero]
  have hψ : ‖ψ‖ = ‖f‖ := rfl
  rw [hψ]
  have hμ : β * μ * (n * ‖f‖ ^ 2) ≤ β * |μ| * (n * ‖f‖ ^ 2) := by
    gcongr; exact le_abs_self μ
  nlinarith [sX, hV, hμ]

end NYMomentum.L

end
