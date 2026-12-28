module

public import NYMomentum.Lib.I.Kms
public import NYMomentum.Lib.A.SectorPerm
public import NYMomentum.Frozen.LocalFormLowerNonneg
public import NYMomentum.Frozen.TraceLocalK

/-!
# Existence of the grand-canonical local Gibbs state for `W ≥ 0`

`Tr_n e^{-K_n} ≤ e^{Cn} T^n / n!` with `T = ∑_k e^{-β_* |p_k|²/4}`: Peierls-Jensen in an eigenbasis,
and the antisymmetrization of a plane wave has square norm at most `1/n!`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- `∑_K ∏_j f(K_j) = (∑_k f(k))^n`. -/
theorem tsum_fin_prod {α : Type*} (f : α → ℝ≥0∞) (n : ℕ) :
    ∑' K : Fin n → α, ∏ j, f (K j) = (∑' k, f k) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).tsum_eq, _root_.tsum_prod', pow_succ, mul_comm,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [← ih, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun K => ?_
    rw [Fin.prod_univ_succ]
    rfl

/-- The antisymmetrization of a plane wave has square norm at most `1/n!`. -/
theorem norm_antisymm_planeBasis_sq_le (K : Fin n → Mode d) :
    ‖A.antisymm d L n (A.planeBasis d L n K)‖ ^ 2 ≤ ((n.factorial : ℝ))⁻¹ := by
  classical
  set φ := A.antisymm d L n (A.planeBasis d L n K) with hφ
  have hφm : φ ∈ sector d L n := A.antisymm_mem _
  have h1 : ((‖φ‖ ^ 2 : ℝ) : ℂ) = coeff φ K := by
    rw [A.coeff_eq_inner, ← inner_conj_symm, ← A.inner_antisymm hφm, inner_self_eq_norm_sq_to_K]
    simp
  by_cases hK : Function.Injective K
  · have h2 : coeff φ K = ((n.factorial : ℂ))⁻¹ := by
      rw [A.coeff_eq_inner, hφ, A.antisymm_apply, inner_smul_right, inner_sum,
        Finset.sum_eq_single 1]
      · rw [inner_smul_right, A.permOp_planeBasis]
        have : K ∘ (1 : Equiv.Perm (Fin n)).symm = K := rfl
        rw [this, inner_self_eq_norm_sq_to_K, (A.planeBasis d L n).orthonormal.1 K]
        simp
      · intro σ _ hσ
        rw [inner_smul_right, A.permOp_planeBasis, (A.planeBasis d L n).orthonormal.2, mul_zero]
        intro h
        refine hσ (Equiv.ext fun j => ?_)
        have := congrFun h (σ j)
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
        exact hK this
      · simp
    have h3 : ((‖φ‖ ^ 2 : ℝ) : ℂ) = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [h1, h2]; push_cast; rfl
    exact (Complex.ofReal_injective h3).le
  · obtain ⟨a, b, hab, hne⟩ : ∃ a b, K a = K b ∧ a ≠ b := by
      simpa [Function.Injective] using hK
    have h2 := (C.mem_sector_iff_coeff φ).1 hφm (Equiv.swap a b) K
    have h3 : K ∘ Equiv.swap a b = K := by
      funext j
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h h'
      · rw [h, hab]
      · rw [h', hab]
      · rfl
    rw [h3, Equiv.Perm.sign_swap hne] at h2
    have h4 : coeff φ K = 0 := by
      push_cast at h2
      linear_combination (1 / 2 : ℂ) * h2
    rw [h4] at h1
    have h5 : ‖φ‖ ^ 2 = 0 := by exact_mod_cast h1
    rw [h5]; positivity

/-- The Gaussian weight of the `n`-particle sector is at most `T^n/n!`. -/
theorem gaussWeight_le {κ : Type*} (b : HilbertBasis κ ℂ (sector d L n)) (a : ℝ) :
    C.gaussWeight b a ≤ ENNReal.ofReal ((n.factorial : ℝ)⁻¹) *
      (∑' k : Mode d, ENNReal.ofReal (Real.exp (-(a * ‖momentum L k‖ ^ 2)))) ^ n := by
  have ho : Orthonormal ℂ fun k => (b k : L2 d L n) :=
    b.orthonormal.comp_linearIsometry (sector d L n).subtypeₗᵢ
  rw [C.gaussWeight, _root_.tsum_comm, ← tsum_fin_prod, ← ENNReal.tsum_mul_left]
  refine _root_.tsum_le_tsum fun K => ?_
  set φ := A.antisymm d L n (A.planeBasis d L n K) with hφ
  have h1 (k : κ) : ‖coeff (b k : L2 d L n) K‖ = ‖⟪(b k : L2 d L n), φ⟫_ℂ‖ := by
    rw [hφ, A.inner_antisymm (b k).2, A.coeff_eq_inner, norm_inner_symm]
  have h2 := ho.tsum_inner_products_le (x := φ)
  have h3 := ho.inner_products_summable (x := φ)
  have h4 : ∏ j, ENNReal.ofReal (Real.exp (-(a * ‖momentum L (K j)‖ ^ 2))) =
      ENNReal.ofReal (Real.exp (-(a * C.sqMom L K))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
      C.sqMom, Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp only [EuclideanSpace.real_norm_sq_eq]
  rw [h4]
  simp only [h1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (h3.mul_right _), tsum_mul_right,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (h2.trans (norm_antisymm_planeBasis_sq_le K)) (Real.exp_pos _).le)

/-- `Tr_n e^{-K_n} ≤ e^{Cn} T^n/n!` with `C` independent of `n`, for `W ≥ 0`. -/
theorem exists_trace_le (hβ : 0 < βs) (W : Interaction d R) (h0 : ∀ x, 0 ≤ W.toFun x)
    (m : Multipliers d L βs) : ∃ C₀ : ℝ, ∀ (n : ℕ) (B : sector d L n →L[ℂ] sector d L n),
      IsNegExp _ (isSelfAdjoint_localK hβ W m n) B →
      B.positiveTrace ≤ ENNReal.ofReal ((n.factorial : ℝ)⁻¹) * (ENNReal.ofReal (Real.exp C₀) *
        ∑' k : Mode d, ENNReal.ofReal (Real.exp (-(βs / 4 * ‖momentum L k‖ ^ 2)))) ^ n := by
  obtain ⟨C₀, hC₀⟩ := localForm_lower_nonneg hβ W h0 m
  refine ⟨C₀, fun n B hB => ?_⟩
  obtain ⟨κ, b, lam, hb⟩ := exists_eigenbasis hβ W m n
  obtain ⟨c, hc⟩ := exists_lower hβ W m n
  have h1 : B.positiveTrace ≤ ENNReal.ofReal (Real.exp (C₀ * n)) * C.gaussWeight b (βs / 4) := by
    rw [C.positiveTrace_isNegExp _ hc hB b lam hb, C.gaussWeight, ← ENNReal.tsum_mul_left]
    refine _root_.tsum_le_tsum fun k => ?_
    obtain ⟨hk, h⟩ := hb k
    have hn : ‖b k‖ = 1 := b.orthonormal.1 k
    have hg : (b k, (lam k : ℂ) • b k) ∈ localGraph W m n := by
      rw [← graph_localK hβ]
      exact (LinearPMap.mem_graph_iff _).2 ⟨⟨b k, hk⟩, rfl, h⟩
    obtain ⟨D, hD, hf⟩ := hg
    have h2 := hf (b k) D hD
    have h3 := hC₀ n (b k) D hD
    have hS : HasSum (fun K => C.sqMom L K * ‖coeff (b k : L2 d L n) K‖ ^ 2)
        (∑ j, ∑ i, ‖D j i‖ ^ 2) := by
      have h2 : HasSum (fun K => ∑ j, ∑ i, ‖coeff (D j i) K‖ ^ 2) (∑ j, ∑ i, ‖D j i‖ ^ 2) :=
        hasSum_sum fun j _ => hasSum_sum fun i _ => C.hasSum_norm_coeff_sq _
      refine h2.congr_fun fun K => ?_
      rw [C.sqMom, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hD j i K, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    set S := ∑ j, ∑ i, ‖D j i‖ ^ 2 with hSdef
    have hlam : βs / 4 * S - C₀ * n ≤ lam k := by
      have h4 : (localForm W m (b k : L2 d L n) (b k : L2 d L n) D D).re = lam k := by
        rw [h2]
        have e1 : ⟪b k, (lam k : ℂ) • b k⟫_ℂ = lam k * ⟪b k, b k⟫_ℂ :=
          inner_smul_right (𝕜 := ℂ) (b k) (b k) (lam k : ℂ)
        refine (congrArg Complex.re e1).trans ?_
        rw [inner_self_eq_norm_sq_to_K, hn]; simp
      rw [h4, hn] at h3
      simp only [← Finset.sum_div, ← hSdef] at h3
      linarith
    have hw : HasSum (fun K => ‖coeff (b k : L2 d L n) K‖ ^ 2) 1 := by
      have h2 := C.hasSum_norm_coeff_sq (b k : L2 d L n)
      rwa [Submodule.norm_coe, hn, one_pow] at h2
    obtain ⟨h5, h6⟩ := C.exp_neg_le_tsum (fun K => sq_nonneg _) hw
      (fun K => C.sqMom_nonneg (L := L) K) hS (a := βs / 4) (by positivity)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun K => by positivity) h5,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (-lam k) ≤ Real.exp (C₀ * n) * Real.exp (-(βs / 4 * S)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
  refine h1.trans ((mul_le_mul_right (gaussWeight_le b _) _).trans (le_of_eq ?_))
  rw [mul_pow, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul, mul_comm C₀]
  ring

/-- The one-particle Gaussian sum is finite. -/
theorem tsum_gaussian_lt_top {a : ℝ} (ha : 0 < a) :
    ∑' k : Mode d, ENNReal.ofReal (Real.exp (-(a * ‖momentum L k‖ ^ 2))) < ∞ := by
  have h := C.summable_exp_sqMom (d := d) (L := L) (n := 1) ha
  have h' : Summable fun k : Mode d => Real.exp (-(a * ‖momentum L k‖ ^ 2)) := by
    refine (h.comp_injective (i := fun k : Mode d => fun _ : Fin 1 => k)
      fun k l h => congrFun h 0).congr fun k => ?_
    simp [C.sqMom, EuclideanSpace.real_norm_sq_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (Real.exp_pos _).le) h']
  exact ENNReal.ofReal_lt_top

/-- The partition function is finite for `W ≥ 0`. -/
theorem partition_lt_top (hβ : 0 < βs) (W : Interaction d R) (h0 : ∀ x, 0 ≤ W.toFun x)
    (m : Multipliers d L βs) {B : ∀ n, sector d L n →L[ℂ] sector d L n}
    (hB : ∀ n, IsNegExp _ (isSelfAdjoint_localK hβ W m n) (B n)) :
    ∑' n, (B n).positiveTrace < ∞ := by
  obtain ⟨C₀, hC₀⟩ := exists_trace_le hβ W h0 m
  set T := ENNReal.ofReal (Real.exp C₀) *
    ∑' k : Mode d, ENNReal.ofReal (Real.exp (-(βs / 4 * ‖momentum L k‖ ^ 2)))
  have hT : T ≠ ∞ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (tsum_gaussian_lt_top (by positivity))).ne
  refine (_root_.tsum_le_tsum fun n => hC₀ n (B n) (hB n)).trans_lt ?_
  have h1 (n : ℕ) : ENNReal.ofReal ((n.factorial : ℝ)⁻¹) * T ^ n =
      ENNReal.ofReal (T.toReal ^ n / n.factorial) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hT]
  simp only [h1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial _)]
  exact ENNReal.ofReal_lt_top

/-- A family of sector operators with finite total trace defines a grand-canonical state. -/
theorem exists_isGrandCanonical {A : SectorOps d L} (hA : ∀ n, IsSelfAdjoint (A n))
    {B : ∀ n, sector d L n →L[ℂ] sector d L n} (hB : ∀ n, IsNegExp (A n) (hA n) (B n))
    (hpos : ∀ n, (B n).IsPositive) (hZ : ∑' n, (B n).positiveTrace ≠ ∞)
    (hZ0 : ∑' n, (B n).positiveTrace ≠ 0) : ∃ Γ : DensityMatrix d L, IsGrandCanonical A hA Γ := by
  set Z := ∑' n, (B n).positiveTrace with hZdef
  have hZr : 0 < Z.toReal := ENNReal.toReal_pos hZ0 hZ
  have hbd (n : ℕ) : ‖B n‖ ≤ Z.toReal := by
    have h1 : ‖B n‖ₑ ≤ (B n).positiveTrace := by
      rw [(hpos n).positiveTrace_eq_nuclearENorm]
      exact ContinuousLinearMap.enorm_le_nuclearENorm _
    have h2 : ENNReal.ofReal ‖B n‖ ≤ Z := by
      refine (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (B n))).le.trans ?_
      exact h1.trans (hZdef ▸ _root_.le_tsum (fun n => (B n).positiveTrace) n)
    exact (ENNReal.ofReal_le_iff_le_toReal hZ).1 h2
  set T : Fock d L →L[ℂ] Fock d L := lp.mapCLM 2 B hZr.le hbd with hT
  have hTa (Ψ : Fock d L) (n : ℕ) : T Ψ n = B n (Ψ n) := rfl
  have hTpos : T.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff_complex]
    intro Ψ
    have h1 : HasSum (fun n => ⟪B n (Ψ n), Ψ n⟫_ℂ) ⟪T Ψ, Ψ⟫_ℂ := lp.hasSum_inner (T Ψ) Ψ
    have h2 (n : ℕ) := ((ContinuousLinearMap.isPositive_iff_complex (B n)).1 (hpos n)) (Ψ n)
    have h3 := Complex.hasSum_re h1
    have h4 : HasSum (fun n => ⟪B n (Ψ n), Ψ n⟫_ℂ) (((⟪T Ψ, Ψ⟫_ℂ).re : ℝ) : ℂ) := by
      refine (Complex.hasSum_ofReal.2 h3).congr_fun fun n => ?_
      exact (h2 n).1.symm
    exact ⟨h4.unique h1, h3.nonneg fun n => (h2 n).2⟩
  have hTtr : T.positiveTrace = Z := by
    obtain ⟨ι, c, b, hb⟩ := exists_fockBasis d L
    have hc (n : ℕ) : ∃ b' : HilbertBasis (ι n) ℂ (sector d L n), ∀ i, b' i = c n i := by
      have ho : Orthonormal ℂ (c n) := by
        refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · have h := b.orthonormal.1 ⟨n, i⟩
          rwa [hb, lp.norm_single (by simp)] at h
        · have h : ⟪b ⟨n, i⟩, b ⟨n, j⟩⟫_ℂ = 0 := b.orthonormal.2 (by simpa using hij)
          rwa [hb, hb, inner_single, lp.single_apply_self] at h
      have hbot : (Submodule.span ℂ (Set.range (c n)))ᗮ = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
        rw [Submodule.mem_orthogonal] at hx
        have h0 : (lp.single 2 n x : Fock d L) = 0 := by
          refine b.repr.injective (lp.ext (funext fun i => ?_))
          rw [HilbertBasis.repr_apply_apply, map_zero, hb, inner_single]
          obtain ⟨m, i⟩ := i
          by_cases h : m = n
          · subst h
            rw [lp.single_apply_self]
            exact hx _ (Submodule.subset_span ⟨i, rfl⟩)
          · rw [lp.single_apply_ne _ _ _ h, inner_zero_right]; rfl
        have h1 := congrArg (fun Ψ : Fock d L => Ψ n) h0
        simpa using h1
      exact ⟨HilbertBasis.mkOfOrthogonalEqBot ho hbot, fun i => by
        rw [HilbertBasis.coe_mkOfOrthogonalEqBot]⟩
    choose b' hb' using hc
    rw [hTpos.positiveTrace_eq_tsum b, _root_.tsum_sigma', hZdef]
    refine tsum_congr fun n => ?_
    rw [(hpos n).positiveTrace_eq_tsum (b' n)]
    refine tsum_congr fun i => ?_
    rw [hb, inner_single, hTa, lp.single_apply_self, hb']
  refine ⟨⟨((Z.toReal⁻¹ : ℝ) : ℂ) • T, ?_, ?_⟩, B, hB, hZ, fun Ψ n => ?_⟩
  · exact hTpos.smul_of_nonneg (by exact_mod_cast (inv_pos.2 hZr).le)
  · have h1 := ContinuousLinearMap.positiveTrace_smul (𝕜 := ℂ) (Z⁻¹).toNNReal T
    have h2 : (((Z⁻¹).toNNReal : ℝ)) = Z.toReal⁻¹ := by
      rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_inv]
    rw [h2, hTtr, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 hZ0), ENNReal.inv_mul_cancel hZ0 hZ] at h1
    exact h1
  · rfl

/-- **Existence of the grand-canonical local Gibbs state for `W ≥ 0`.** -/
theorem exists_localGibbs (hd : 1 ≤ d) (hβ : 0 < βs) (W : Interaction d R)
    (h0 : ∀ x, 0 ≤ W.toFun x) (m : Multipliers d L βs) :
    ∃ Γ : DensityMatrix d L, IsLocalGibbs hβ W m Γ := by
  choose B hB hpos hfin using fun n => trace_localK (L := L) hd hβ W m n
  refine exists_isGrandCanonical (isSelfAdjoint_localK hβ W m) hB (fun n => ?_)
    (partition_lt_top hβ W h0 m hB).ne fun h => ?_
  · obtain ⟨c, hc⟩ := exists_lower hβ W m n
    exact C.isPositive_of_isNegExp _ hc (hB n)
  · exact (hpos 0).ne' (tsum_eq_zero_iff.1 h 0)

end NYMomentum.I

end
