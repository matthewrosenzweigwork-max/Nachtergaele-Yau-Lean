module

public import NYMomentum.Lib.L.Expect
public import NYMomentum.Lib.L.Peierls
public import NYMomentum.Lib.L.Slater
public import NYMomentum.Lib.E.FiniteVolume

/-!
# Kinetic energy and `⟨H + B𝒩⟩` (tex 2056-2061)

`T ≤ H + B𝒩` as quadratic forms by stability. In an eigenbasis of `H + B𝒩` this reads
`T(ψ) ≤ ∑_k λ_k |⟨b_k, ψ⟩|²` for all `ψ` (both sides may be infinite), and `∑_k λ_k |⟨b_k, ψ⟩|²` is at most the
form of `ψ` if `ψ ∈ H¹`. Summation over the vectors of the density matrix gives both bounds.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.L

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- The form of `H + B𝒩`. -/
theorem form_homK (W : Interaction d R) (B : ℝ) {f : L2 d L n} {D : Fin n → Fin d → L2 d L n}
    (hD : IsMomentum f D) :
    (localForm W (I.constM L 1 (-B) (0 : Space d)) f f D D).re =
      kin f + (∫ X, pairPotential W X * ‖f X‖ ^ 2) + B * n * ‖f‖ ^ 2 := by
  have eB (j : Fin n) (i : Fin d) :
      (⟪D j i, C.mulOp (C.symB (I.constM L 1 (-B) (0 : Space d)) j) (D j i)⟫_ℂ).re = ‖D j i‖ ^ 2 := by
    rw [show C.mulOp (C.symB (I.constM L 1 (-B) (0 : Space d)) j) (D j i) = ((1 : ℝ) : ℂ) • D j i from
      I.mulOp_const 1 _, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul, one_mul]
    norm_cast
  have eZ (j : Fin n) : (⟪f, C.mulOp (C.symZ (I.constM L 1 (-B) (0 : Space d)) j) f⟫_ℂ).re =
      -B * ‖f‖ ^ 2 := by
    rw [show C.mulOp (C.symZ (I.constM L 1 (-B) (0 : Space d)) j) f = ((1 * -B : ℝ) : ℂ) • f from
      I.mulOp_const (1 * -B) _, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul,
      one_mul]
    norm_cast
  have eX (j : Fin n) (i : Fin d) :
      (⟪f, C.mulOp (C.symX (I.constM L 1 (-B) (0 : Space d)) j i) (D j i)⟫_ℂ).re = 0 := by
    rw [show C.mulOp (C.symX (I.constM L 1 (-B) (0 : Space d)) j i) (D j i) =
      ((1 * (0 : Space d).ofLp i : ℝ) : ℂ) • D j i from I.mulOp_const (1 * (0 : Space d).ofLp i) _]
    simp
  have eV : (⟪f, C.mulOp (C.symV W (I.constM L 1 (-B) (0 : Space d))) f⟫_ℂ).re =
      ∫ X, pairPotential W X * ‖f X‖ ^ 2 := by
    have h := C.bddMeas_symV (n := n) W (I.constM L 1 (-B) (0 : Space d))
    rw [C.inner_mulOp h, ← RCLike.re_eq_complex_re, ← integral_re (C.integrable_mulOp h f f)]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    beta_reduce
    rw [symV_constM, one_mul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [C.re_localForm_self, eV, kin_eq hD]
  simp only [eB, eZ, eX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `T ≤ H + B𝒩`. -/
theorem kin_le_form (W : Interaction d R) (hL : 2 * R < L) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) {f : L2 d L n}
    {D : Fin n → Fin d → L2 d L n} (hD : IsMomentum f D) :
    kin f ≤ (localForm W (I.constM L 1 (-B) (0 : Space d)) f f D D).re := by
  have h := C.bddMeas_symV (n := n) W (I.constM L 1 (-B) (0 : Space d))
  have h1 := C.mul_norm_sq_le_re_inner_mulOp h (c := -B * n) (.of_forall fun X => by
    rw [symV_constM, one_mul]; exact pairPotential_lower W hL hB hS X) f
  have h2 : (⟪f, C.mulOp (C.symV W (I.constM L 1 (-B) (0 : Space d))) f⟫_ℂ).re =
      ∫ X, pairPotential W X * ‖f X‖ ^ 2 := by
    rw [C.inner_mulOp h, ← RCLike.re_eq_complex_re, ← integral_re (C.integrable_mulOp h f f)]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    beta_reduce
    rw [symV_constM, one_mul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [form_homK W B hD]
  linarith

/-- The kinetic energy as an extended number, for all vectors. -/
def kinE (f : L2 d L n) : ℝ≥0∞ := ∑' K, ENNReal.ofReal (1 / 2 * (C.sqMom L K * ‖coeff f K‖ ^ 2))

/-- `T(ψ) ≤ ∑_k λ_k |⟨b_k, ψ⟩|²` for all vectors. -/
theorem kinE_le (W : Interaction d R) (hL : 2 * R < L) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) {κ : Type*}
    (b : HilbertBasis κ ℂ (sector d L n)) {lam : κ → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hgr : ∀ k, (b k, (lam k : ℂ) • b k) ∈ (homK W L 1 (-B) 0 n).graph) (ψ : sector d L n) :
    kinE (ψ : L2 d L n) ≤ ∑' k, ENNReal.ofReal (lam k * ‖⟪b k, ψ⟫_ℂ‖ ^ 2) := by
  classical
  set m := I.constM L 1 (-B) (0 : Space d) with hm
  have hb (k : κ) : ∃ E : Fin n → Fin d → L2 d L n, IsMomentum (b k : L2 d L n) E ∧
      ∀ (φ : sector d L n) (Dφ), IsMomentum (φ : L2 d L n) Dφ →
        localForm W m (φ : L2 d L n) (b k : L2 d L n) Dφ E = lam k * ⟪φ, b k⟫_ℂ := by
    have h := hgr k
    rw [homK_eq_localK_apply W one_pos, graph_localK one_pos] at h
    obtain ⟨E, hE, h⟩ := h
    refine ⟨E, hE, fun φ Dφ hφ => ?_⟩
    rw [h φ Dφ hφ]
    exact inner_smul_right φ (b k) (lam k : ℂ)
  choose E hE hform using hb
  set c : κ → ℂ := fun k => ⟪b k, ψ⟫_ℂ with hc
  let p : Finset κ → sector d L n := fun F => ∑ k ∈ F, c k • b k
  have hp : Tendsto p atTop (𝓝 ψ) := by
    have h := b.hasSum_repr ψ
    simp only [b.repr_apply_apply] at h
    exact h
  have hcoe (F : Finset κ) : (p F : L2 d L n) = ∑ k ∈ F, c k • (b k : L2 d L n) := by simp [p]
  have hpm (F : Finset κ) : IsMomentum (p F : L2 d L n) (∑ k ∈ F, c k • E k) := by
    rw [hcoe]; exact I.isMomentum_sum F c hE
  have hF (F : Finset κ) : kin (p F : L2 d L n) ≤ ∑ k ∈ F, lam k * ‖c k‖ ^ 2 := by
    refine (kin_le_form W hL hB hS (hpm F)).trans (le_of_eq ?_)
    have h1 : localForm W m (p F : L2 d L n) (p F : L2 d L n) (∑ k ∈ F, c k • E k)
        (∑ k ∈ F, c k • E k) = ((∑ k ∈ F, lam k * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [show localForm W m (p F : L2 d L n) (p F : L2 d L n) (∑ k ∈ F, c k • E k)
        (∑ k ∈ F, c k • E k) = localForm W m (p F : L2 d L n) (∑ k ∈ F, c k • (b k : L2 d L n))
          (∑ k ∈ F, c k • E k) (∑ k ∈ F, c k • E k) by rw [← hcoe]]
      rw [I.localForm_sum_right, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hform k (p F) _ (hpm F), ← inner_conj_symm, b.orthonormal.inner_right_sum c hk, mul_left_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [h1, Complex.ofReal_re]
  rw [kinE, _root_.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  have hcont (K : Fin n → Mode d) : Tendsto (fun F => coeff (p F : L2 d L n) K) atTop
      (𝓝 (coeff (ψ : L2 d L n) K)) := by
    have h : Tendsto (fun F => (p F : L2 d L n)) atTop (𝓝 (ψ : L2 d L n)) :=
      (continuous_subtypeVal.tendsto ψ).comp hp
    simp only [A.coeff_eq_inner]
    exact tendsto_const_nhds.inner h
  have h0 (f : L2 d L n) (K : Fin n → Mode d) : 0 ≤ 1 / 2 * (C.sqMom L K * ‖coeff f K‖ ^ 2) :=
    mul_nonneg (by norm_num) (mul_nonneg (C.sqMom_nonneg K) (by positivity))
  have hlim : Tendsto (fun F => ∑ K ∈ S, ENNReal.ofReal
      (1 / 2 * (C.sqMom L K * ‖coeff (p F : L2 d L n) K‖ ^ 2))) atTop
      (𝓝 (∑ K ∈ S, ENNReal.ofReal (1 / 2 * (C.sqMom L K * ‖coeff (ψ : L2 d L n) K‖ ^ 2)))) :=
    tendsto_finsetSum _ fun K _ => (ENNReal.continuous_ofReal.tendsto _).comp
      ((((hcont K).norm.pow 2).const_mul _).const_mul _)
  refine le_of_tendsto' hlim fun F => ?_
  have hs := (hasSum_kin (hpm F)).summable.mul_left (1 / 2)
  calc ∑ K ∈ S, ENNReal.ofReal (1 / 2 * (C.sqMom L K * ‖coeff (p F : L2 d L n) K‖ ^ 2))
      ≤ ENNReal.ofReal (kin (p F : L2 d L n)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun K _ => h0 _ K]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [kin, ← tsum_mul_left]
        exact hs.sum_le_tsum S fun K _ => h0 _ K
    _ ≤ ENNReal.ofReal (∑ k ∈ F, lam k * ‖c k‖ ^ 2) := ENNReal.ofReal_le_ofReal (hF F)
    _ = ∑ k ∈ F, ENNReal.ofReal (lam k * ‖c k‖ ^ 2) :=
        ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hlam k) (by positivity)
    _ ≤ _ := _root_.sum_le_tsum F

/-- The eigenvalues of `H + B𝒩` are nonnegative. -/
theorem eigenvalue_nonneg (W : Interaction d R) (hL : 2 * R < L) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) {ψ : sector d L n} (hψ : ‖ψ‖ = 1) {r : ℝ}
    (h : (ψ, (r : ℂ) • ψ) ∈ (homK W L 1 (-B) 0 n).graph) : 0 ≤ r := by
  rw [homK_eq_localK_apply W one_pos, graph_localK one_pos] at h
  obtain ⟨D, hD, h⟩ := h
  have h1 : localForm W (I.constM L 1 (-B) (0 : Space d)) (ψ : L2 d L n) (ψ : L2 d L n) D D =
      ⟪ψ, (r : ℂ) • ψ⟫_ℂ := h ψ D hD
  have h2 := kin_le_form W hL hB hS hD
  rw [h1, sec_inner_smul_right, Complex.re_ofReal_mul, sec_re_inner_self, hψ] at h2
  linarith [kin_nonneg (ψ : L2 d L n)]

/-- The kinetic part of `E.ev` for a sector vector. -/
theorem ev_kin (ψ : sector d L n) :
    E.ev (fun p : Space d => ‖p‖ ^ 2 / 2) (lp.single 2 n ψ : Fock d L) =
      ENNReal.ofReal ((L ^ d)⁻¹) * kinE (ψ : L2 d L n) := by
  rw [E.ev, kinE]
  congr 1
  have h1 : ∑' K, ENNReal.ofReal (1 / 2 * (C.sqMom L K * ‖coeff (ψ : L2 d L n) K‖ ^ 2)) =
      ENNReal.ofReal (1 / 2) * ∑' K, ENNReal.ofReal (C.sqMom L K * ‖coeff (ψ : L2 d L n) K‖ ^ 2) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun K => ENNReal.ofReal_mul (by norm_num)
  rw [h1, tsum_sqMom, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [re_inner_occupation, ← ENNReal.ofReal_mul (p := ‖annihilation (pw L k) _‖ ^ 2) (sq_nonneg _),
    ← ENNReal.ofReal_mul (p := ‖momentum L k‖ ^ 2) (sq_nonneg _),
    ← ENNReal.ofReal_mul (p := (1 / 2 : ℝ)) (by norm_num)]
  congr 1; ring

/-- The diagonal element in terms of the vectors of the density matrix. -/
theorem ofReal_occ_eq {Γ : DensityMatrix d L} {ι : Type*} {v : ι → Fock d L}
    (hv : ∀ X : Fock d L →L[ℂ] Fock d L, HasSum (fun i => ⟪v i, X (v i)⟫_ℂ) (Γ.op ∘L X).trace)
    (ψ : sector d L n) :
    ENNReal.ofReal (occ Γ ψ) = ∑' i, ENNReal.ofReal (‖⟪ψ, v i n⟫_ℂ‖ ^ 2) := by
  set e : Fock d L := lp.single 2 n ψ with he
  have h1 := hv (InnerProductSpace.rankOne ℂ e e)
  rw [InnerProductSpace.comp_rankOne, ContinuousLinearMap.trace_rankOne] at h1
  have h2 := Complex.hasSum_re h1
  have h3 : HasSum (fun i => ‖⟪ψ, v i n⟫_ℂ‖ ^ 2) (occ Γ ψ) := by
    refine h2.congr_fun fun i => ?_
    rw [InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm (v i) e, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, he, inner_single]
  rw [← h3.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) h3.summable]

theorem density_ext {Γ Γ' : DensityMatrix d L} (h : Γ.op = Γ'.op) : Γ = Γ' := by
  cases Γ; cases Γ'; cases h; rfl

/-- (tex 2056-2061) `V ⟨T⟩ ≤ ⟨H + B𝒩⟩`. -/
theorem kinetic_le_expect (W : Interaction d R) (hL : 2 * R < L) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) (Γ : DensityMatrix d L) :
    ENNReal.ofReal (L ^ d) * Γ.kineticDensity ≤
      Γ.expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) := by
  have hLd : 0 < L ^ d := pow_pos Fact.out d
  obtain ⟨κ, b, lam, hgr⟩ := exists_basis_homK (L := L) W B
  have hlam (i : Σ n, κ n) : 0 ≤ lam i :=
    eigenvalue_nonneg W hL hB hS ((b i.1).orthonormal.1 i.2) (hgr i)
  obtain ⟨ι, _, v, hn, hv⟩ := E.exists_vec Γ
  have hk : ENNReal.ofReal (L ^ d) * Γ.kineticDensity = ∑' p : ι × ℕ, kinE (v p.1 p.2 : L2 d L p.2) := by
    have h1 : Γ.kineticDensity = ∑' p : ι × ℕ,
        E.ev (fun p : Space d => ‖p‖ ^ 2 / 2) (lp.single 2 p.2 (v p.1 p.2) : Fock d L) := by
      have h2 := E.tsum_ev W hn hv (e := fun p : Space d => ‖p‖ ^ 2 / 2) (by fun_prop) 0
      have h3 : Γ.evolve W 0 = Γ := by
        have h4 : (Γ.evolve W 0).op = Γ.op := by
          rw [E.evolve_op, neg_zero, A.propagator_zero]; rfl
        exact density_ext h4
      have h4 (n : ℕ) (ψ : sector d L n) : sectorPropagator W n 0 ψ = ψ := by
        have h := A.propagator_apply W 0 (lp.single 2 n ψ : Fock d L) n
        rw [A.propagator_zero, ContinuousLinearMap.id_apply, lp.single_apply_self] at h
        exact h.symm
      rw [h3] at h2
      simp only [h4] at h2
      exact h2.symm
    rw [h1, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [ev_kin, ← mul_assoc, ← ENNReal.ofReal_mul hLd.le, mul_inv_cancel₀ hLd.ne', ENNReal.ofReal_one,
      one_mul]
  rw [hk, expect_eq_tsum b _ hgr hlam]
  have h1 (i : Σ n, κ n) : ENNReal.ofReal (lam i * occ Γ (b i.1 i.2)) =
      ∑' j, ENNReal.ofReal (lam i * ‖⟪b i.1 i.2, v j i.1⟫_ℂ‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (hlam i), ofReal_occ_eq hv, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun j => (ENNReal.ofReal_mul (hlam i)).symm
  simp only [h1]
  rw [_root_.tsum_comm, tsum_prod (f := fun (j : ι) (n : ℕ) => kinE (v j n : L2 d L n))]
  refine _root_.tsum_le_tsum fun j => ?_
  rw [tsum_sigma fun (n : ℕ) (k : κ n) =>
    ENNReal.ofReal (lam ⟨n, k⟩ * ‖⟪b n k, v j n⟫_ℂ‖ ^ 2)]
  exact _root_.tsum_le_tsum fun n => kinE_le W hL hB hS (b n) (fun k => hlam ⟨n, k⟩)
    (fun k => hgr ⟨n, k⟩) (v j n)

/-- `⟨H + B𝒩⟩` of a Gibbs state is at most the sum of the forms of its eigenvectors. -/
theorem EigenState.expect_le_form (hβ : 0 < βs) {W : Interaction d R} (hL : 2 * R < L) {B : ℝ}
    (hB : 0 ≤ B) (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j))
    {m : Multipliers d L βs} {S : Set ℕ} {Γ : DensityMatrix d L}
    (E : EigenState (localK W m) S Γ) :
    Γ.expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) ≤
      ∑' i : E.Idx, ENNReal.ofReal (E.p i * (kin (E.vec i : L2 d L i.1) +
        (∫ X, pairPotential W X * ‖(E.vec i : L2 d L i.1) X‖ ^ 2) + B * i.1)) := by
  classical
  obtain ⟨κ, b, lam, hgr⟩ := exists_basis_homK (L := L) W B
  have hlam (i : Σ n, κ n) : 0 ≤ lam i :=
    eigenvalue_nonneg W hL hB hS ((b i.1).orthonormal.1 i.2) (hgr i)
  rw [expect_eq_tsum b _ hgr hlam]
  have h1 (i : Σ n, κ n) : ENNReal.ofReal (lam i * occ Γ (b i.1 i.2)) =
      ∑' l : E.Idx, ENNReal.ofReal (E.p l) * ENNReal.ofReal (lam i *
        ‖⟪b i.1 i.2, (lp.single 2 l.1 (E.vec l) : Fock d L) i.1⟫_ℂ‖ ^ 2) := by
    set e : Fock d L := lp.single 2 i.1 (b i.1 i.2) with he
    have h1 := E.hasSum_trace (InnerProductSpace.rankOne ℂ e e)
    rw [InnerProductSpace.comp_rankOne, ContinuousLinearMap.trace_rankOne] at h1
    have h2 := Complex.hasSum_re h1
    have h3 : HasSum (fun l : E.Idx => E.p l *
        ‖⟪b i.1 i.2, (lp.single 2 l.1 (E.vec l) : Fock d L) i.1⟫_ℂ‖ ^ 2) (occ Γ (b i.1 i.2)) := by
      refine h2.congr_fun fun l => ?_
      rw [InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm _ e, Complex.mul_conj,
        ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq, he, inner_single]
    rw [← h3.tsum_eq, ENNReal.ofReal_mul (hlam i), ENNReal.ofReal_tsum_of_nonneg
      (fun l => mul_nonneg (E.p_nonneg l) (by positivity)) h3.summable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [ENNReal.ofReal_mul (E.p_nonneg l), ENNReal.ofReal_mul (hlam i), mul_left_comm]
  simp only [h1]
  rw [_root_.tsum_comm]
  refine _root_.tsum_le_tsum fun l => ?_
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (E.p_nonneg l)]
  refine mul_le_mul_right ?_ _
  obtain ⟨n, k⟩ := l
  obtain ⟨D, hD⟩ := E.exists_isMomentum hβ ⟨n, k⟩
  obtain ⟨T, hT, hle⟩ := exists_hasSum_form one_pos W (I.constM L 1 (-B) (0 : Space d)) (b n)
    (fun k => lam ⟨n, k⟩) (fun k => by rw [← homK_eq_localK_apply W one_pos]; exact hgr ⟨n, k⟩)
    (E.vec ⟨n, k⟩) hD
  rw [form_homK W B hD, show ‖(E.vec ⟨n, k⟩ : L2 d L n)‖ = 1 from E.norm_vec ⟨n, k⟩, one_pow,
    mul_one] at hle
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hle)
  rw [← hT.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (hlam ⟨n, j⟩) (by positivity)) hT.summable,
    ← (sigma_mk_injective (i := n)).tsum_eq]
  · refine tsum_congr fun j => ?_
    rw [lp.single_apply_self]
  · intro i hi
    by_contra h
    refine hi ?_
    have h2 : i.1 ≠ n := by
      obtain ⟨n', k'⟩ := i
      rintro rfl
      exact h ⟨k', rfl⟩
    beta_reduce
    rw [lp.single_apply_ne _ _ _ h2, inner_zero_right]
    simp

/-- Kinetic bound at all times. -/
theorem EigenState.kinetic_evolve_le_form (hβ : 0 < βs) {W : Interaction d R} (hL : 2 * R < L) {B : ℝ}
    (hB : 0 ≤ B) (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j))
    {m : Multipliers d L βs} {S : Set ℕ} {Γ : DensityMatrix d L}
    (E : EigenState (localK W m) S Γ) (t : ℝ) :
    ENNReal.ofReal (L ^ d) * (Γ.evolve W t).kineticDensity ≤
      ∑' i : E.Idx, ENNReal.ofReal (E.p i * (kin (E.vec i : L2 d L i.1) +
        (∫ X, pairPotential W X * ‖(E.vec i : L2 d L i.1) X‖ ^ 2) + B * i.1)) :=
  (kinetic_le_expect W hL hB hS _).trans
    ((expect_evolve W B Γ t).trans_le (E.expect_le_form hβ hL hB hS))

end NYMomentum.L

end
