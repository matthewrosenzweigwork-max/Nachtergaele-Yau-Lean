module

public import NYMomentum.Lib.L.State

/-!
# The form in an eigenbasis and Peierls' inequality (tex 2016-2040)

For `ψ ∈ H¹` one has `∑_k λ_k |⟨b_k, ψ⟩|² ≤ 𝔨(ψ, ψ)`. By Jensen's inequality and Bessel's inequality,
`∑_j e^{-𝔨(ψ_j, ψ_j)} ≤ Tr e^{-K}` for every orthonormal family `ψ_j ∈ H¹`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.L

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

theorem sec_inner_smul_right (φ ψ : sector d L n) (c : ℂ) : ⟪φ, c • ψ⟫_ℂ = c * ⟪φ, ψ⟫_ℂ :=
  inner_smul_right φ ψ c

theorem sec_inner_smul_left (φ ψ : sector d L n) (c : ℂ) : ⟪c • φ, ψ⟫_ℂ = conj c * ⟪φ, ψ⟫_ℂ :=
  inner_smul_left φ ψ c

theorem sec_re_inner_self (ψ : sector d L n) : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) ψ

/-- The form is bounded below on `H¹`. -/
theorem exists_form_lower (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : L2 d L n) (D : Fin n → Fin d → L2 d L n),
      -C * ‖f‖ ^ 2 ≤ (localForm W m f f D D).re := by
  obtain ⟨c, hc, s, C, h⟩ := C.exists_form_equiv hβ W m n
  refine ⟨|s|, abs_nonneg s, fun f D => ?_⟩
  have h1 := (h f D).1
  have h2 : 0 ≤ c * (‖f‖ ^ 2 + ∑ j, ∑ i, ‖D j i‖ ^ 2) := by positivity
  have h3 : s * ‖f‖ ^ 2 ≤ |s| * ‖f‖ ^ 2 := by gcongr; exact le_abs_self s
  linarith

/-- Completing the square: the form of `ψ` minus its projection on finitely many eigenvectors. -/
theorem localForm_split (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) {κ : Type*}
    (b : HilbertBasis κ ℂ (sector d L n)) (lam : κ → ℝ)
    (hb : ∀ k, (b k, (lam k : ℂ) • b k) ∈ (localK W m n).graph) (F : Finset κ) (ψ : sector d L n)
    {D : Fin n → Fin d → L2 d L n} (hD : IsMomentum (ψ : L2 d L n) D) :
    ∃ (g : sector d L n) (Dg : Fin n → Fin d → L2 d L n),
      ‖ψ‖ ^ 2 = ‖g‖ ^ 2 + ∑ k ∈ F, ‖⟪b k, ψ⟫_ℂ‖ ^ 2 ∧
      (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) D D).re =
        (localForm W m (g : L2 d L n) (g : L2 d L n) Dg Dg).re +
          ∑ k ∈ F, lam k * ‖⟪b k, ψ⟫_ℂ‖ ^ 2 := by
  classical
  have hb' (k : κ) : ∃ E : Fin n → Fin d → L2 d L n, IsMomentum (b k : L2 d L n) E ∧
      ∀ (φ : sector d L n) (Dφ), IsMomentum (φ : L2 d L n) Dφ →
        localForm W m (φ : L2 d L n) (b k : L2 d L n) Dφ E = lam k * ⟪φ, b k⟫_ℂ := by
    have h := hb k
    rw [graph_localK hβ] at h
    obtain ⟨E, hE, h⟩ := h
    refine ⟨E, hE, fun φ Dφ hφ => ?_⟩
    rw [h φ Dφ hφ]
    exact inner_smul_right φ (b k) (lam k : ℂ)
  choose E hE hform using hb'
  set c : κ → ℂ := fun k => ⟪b k, ψ⟫_ℂ with hc
  set p : sector d L n := ∑ k ∈ F, c k • b k with hp
  set Dp : Fin n → Fin d → L2 d L n := ∑ k ∈ F, c k • E k with hDp
  have hpc : (p : L2 d L n) = ∑ k ∈ F, c k • (b k : L2 d L n) := by
    rw [hp]; simp
  have hpm : IsMomentum (p : L2 d L n) Dp := by
    rw [hpc]; exact I.isMomentum_sum F c hE
  set g : sector d L n := ψ - p with hg
  have hgm : IsMomentum (g : L2 d L n) (D - Dp) := C.isMomentum_sub hD hpm
  have hin (k : κ) (hk : k ∈ F) : ⟪b k, p⟫_ℂ = c k := by
    rw [hp]; exact b.orthonormal.inner_right_sum c hk
  have hgb (k : κ) (hk : k ∈ F) : ⟪g, b k⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hg, inner_sub_right, hin k hk, sub_self, map_zero]
  have hform' (φ : sector d L n) (Dφ) (hφ : IsMomentum (φ : L2 d L n) Dφ) :
      localForm W m (φ : L2 d L n) (p : L2 d L n) Dφ Dp = ∑ k ∈ F, c k * (lam k * ⟪φ, b k⟫_ℂ) := by
    rw [hpc, hDp, I.localForm_sum_right]
    exact Finset.sum_congr rfl fun k _ => by rw [hform k φ Dφ hφ]
  have h1 : localForm W m (g : L2 d L n) (p : L2 d L n) (D - Dp) Dp = 0 := by
    rw [hform' g _ hgm]
    exact Finset.sum_eq_zero fun k hk => by rw [hgb k hk, mul_zero, mul_zero]
  have h2 : localForm W m (p : L2 d L n) (p : L2 d L n) Dp Dp =
      ((∑ k ∈ F, lam k * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [hform' p _ hpm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← inner_conj_symm, hin k hk, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hsum : (ψ : L2 d L n) = (g : L2 d L n) + (p : L2 d L n) := by
    rw [← Submodule.coe_add, hg, sub_add_cancel]
  have hsumD : D = (D - Dp) + Dp := (sub_add_cancel _ _).symm
  refine ⟨g, D - Dp, ?_, ?_⟩
  · have h3 : ⟪g, p⟫_ℂ = 0 := by
      rw [hp, inner_sum]
      exact Finset.sum_eq_zero fun k hk => by rw [sec_inner_smul_right, hgb k hk, mul_zero]
    have h4 : ‖p‖ ^ 2 = ∑ k ∈ F, ‖c k‖ ^ 2 := by
      have h5 : ⟪p, p⟫_ℂ = ((∑ k ∈ F, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hp, sum_inner]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [sec_inner_smul_left, ← hp, hin k hk, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h7 := congrArg Complex.re h5
      rwa [sec_re_inner_self, Complex.ofReal_re] at h7
    have h6 : ψ = g + p := (sub_add_cancel _ _).symm
    conv_lhs => rw [h6]
    rw [@norm_add_sq ℂ, h3, h4]
    simp only [map_zero, mul_zero, add_zero, hc]
  · have e1 : localForm W m (g : L2 d L n) (ψ : L2 d L n) (D - Dp) D =
        localForm W m (g : L2 d L n) (g : L2 d L n) (D - Dp) (D - Dp) := by
      conv_lhs => rw [hsum, hsumD]
      rw [C.localForm_add_right, ← hsumD, h1, add_zero]
    have e2 : localForm W m (p : L2 d L n) (ψ : L2 d L n) Dp D =
        localForm W m (p : L2 d L n) (p : L2 d L n) Dp Dp := by
      conv_lhs => rw [hsum, hsumD]
      rw [C.localForm_add_right, ← C.localForm_conj W m (g : L2 d L n), h1, map_zero, zero_add]
    have e3 : localForm W m (ψ : L2 d L n) (ψ : L2 d L n) D D =
        localForm W m (ψ : L2 d L n) (g : L2 d L n) D (D - Dp) +
          localForm W m (ψ : L2 d L n) (p : L2 d L n) D Dp := by
      rw [← C.localForm_add_right, ← hsum, ← hsumD]
    rw [e3, Complex.add_re, ← C.localForm_conj W m (g : L2 d L n), e1,
      ← C.localForm_conj W m (p : L2 d L n), e2, h2, Complex.conj_re, Complex.conj_re,
      Complex.ofReal_re]

/-- `∑_k λ_k |⟨b_k, ψ⟩|² ≤ 𝔨(ψ, ψ)` for `ψ ∈ H¹`. -/
theorem exists_hasSum_form (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) {κ : Type*}
    (b : HilbertBasis κ ℂ (sector d L n)) (lam : κ → ℝ)
    (hb : ∀ k, (b k, (lam k : ℂ) • b k) ∈ (localK W m n).graph) (ψ : sector d L n)
    {D : Fin n → Fin d → L2 d L n} (hD : IsMomentum (ψ : L2 d L n) D) :
    ∃ S : ℝ, HasSum (fun k => lam k * ‖⟪b k, ψ⟫_ℂ‖ ^ 2) S ∧
      S ≤ (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) D D).re := by
  obtain ⟨C₀, hC, hlow⟩ := exists_form_lower hβ W m n
  have hlam (k : κ) : 0 ≤ lam k + C₀ := by
    have h := hb k
    rw [graph_localK hβ] at h
    obtain ⟨E, hE, h⟩ := h
    have h1 := h (b k) E hE
    have h2 := hlow (b k : L2 d L n) E
    have h3 : (⟪b k, (lam k : ℂ) • b k⟫_ℂ).re = lam k := by
      rw [sec_inner_smul_right, Complex.re_ofReal_mul, sec_re_inner_self, b.orthonormal.1 k]; simp
    rw [show localForm W m (b k : L2 d L n) (b k : L2 d L n) E E = ⟪b k, (lam k : ℂ) • b k⟫_ℂ from h1,
      h3, show ‖(b k : L2 d L n)‖ = 1 from b.orthonormal.1 k] at h2
    linarith
  have hbd (F : Finset κ) : ∑ k ∈ F, (lam k + C₀) * ‖⟪b k, ψ⟫_ℂ‖ ^ 2 ≤
      (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) D D).re + C₀ * ‖ψ‖ ^ 2 := by
    obtain ⟨g, Dg, h1, h2⟩ := localForm_split hβ W m b lam hb F ψ hD
    have h3 := hlow (g : L2 d L n) Dg
    have h4 : ‖(g : L2 d L n)‖ = ‖g‖ := rfl
    rw [h4] at h3
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2]
    linarith
  have hs : Summable fun k => (lam k + C₀) * ‖⟪b k, ψ⟫_ℂ‖ ^ 2 :=
    summable_of_sum_le (fun k => mul_nonneg (hlam k) (by positivity)) hbd
  have hn := (b.hasSum_norm_inner_sq ψ).mul_left C₀
  refine ⟨_, (hs.hasSum.sub hn).congr_fun fun k => by ring, ?_⟩
  have := hs.tsum_le_of_sum_le hbd
  linarith

/-- One vector: Jensen's inequality for the spectral measure of `ψ`. -/
theorem exp_neg_form_le (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) {κ : Type*}
    (b : HilbertBasis κ ℂ (sector d L n)) (lam : κ → ℝ)
    (hb : ∀ k, (b k, (lam k : ℂ) • b k) ∈ (localK W m n).graph) (ψ : sector d L n) (hψ : ‖ψ‖ = 1)
    {D : Fin n → Fin d → L2 d L n} (hD : IsMomentum (ψ : L2 d L n) D) :
    ENNReal.ofReal (Real.exp (-(localForm W m (ψ : L2 d L n) (ψ : L2 d L n) D D).re)) ≤
      ∑' k, ENNReal.ofReal (‖⟪b k, ψ⟫_ℂ‖ ^ 2) * ENNReal.ofReal (Real.exp (-lam k)) := by
  obtain ⟨S, hS, hle⟩ := exists_hasSum_form hβ W m b lam hb ψ hD
  obtain ⟨C₀, hC, hlow⟩ := exists_form_lower hβ W m n
  have hlam (k : κ) : 0 ≤ lam k + C₀ := by
    have h := hb k
    rw [graph_localK hβ] at h
    obtain ⟨E, hE, h⟩ := h
    have h1 := h (b k) E hE
    have h2 := hlow (b k : L2 d L n) E
    have h3 : (⟪b k, (lam k : ℂ) • b k⟫_ℂ).re = lam k := by
      rw [sec_inner_smul_right, Complex.re_ofReal_mul, sec_re_inner_self, b.orthonormal.1 k]; simp
    rw [show localForm W m (b k : L2 d L n) (b k : L2 d L n) E E = ⟪b k, (lam k : ℂ) • b k⟫_ℂ from h1,
      h3, show ‖(b k : L2 d L n)‖ = 1 from b.orthonormal.1 k] at h2
    linarith
  have hn := b.hasSum_norm_inner_sq ψ
  rw [hψ, one_pow] at hn
  have hS' : HasSum (fun k => (lam k + C₀) * ‖⟪b k, ψ⟫_ℂ‖ ^ 2) (S + C₀) := by
    have := hS.add (hn.mul_left C₀)
    rw [mul_one] at this
    exact this.congr_fun fun k => by ring
  obtain ⟨h1, h2⟩ := C.exp_neg_le_tsum (fun k => by positivity) hn hlam hS' zero_le_one
  have h3 (k : κ) : ‖⟪b k, ψ⟫_ℂ‖ ^ 2 * Real.exp (-lam k) =
      Real.exp C₀ * (‖⟪b k, ψ⟫_ℂ‖ ^ 2 * Real.exp (-(1 * (lam k + C₀)))) := by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  simp only [← ENNReal.ofReal_mul (sq_nonneg ‖_‖), h3]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (h1.mul_left _), tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.exp (-(localForm W m (ψ : L2 d L n) (ψ : L2 d L n) D D).re) ≤ Real.exp (-S) :=
        Real.exp_le_exp.2 (neg_le_neg hle)
    _ = Real.exp C₀ * Real.exp (-(1 * (S + C₀))) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by gcongr

/-- **Peierls' inequality** for a finite orthonormal family of sector vectors in `H¹`. -/
theorem peierls (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) {κ : ℕ → Type}
    (b : ∀ n, HilbertBasis (κ n) ℂ (sector d L n)) (lam : (Σ n, κ n) → ℝ)
    (hb : ∀ i : Σ n, κ n, (b i.1 i.2, (lam i : ℂ) • b i.1 i.2) ∈ (localK W m i.1).graph)
    {J : Type*} [Fintype J] (N : J → ℕ) (ψ : ∀ j, sector d L (N j))
    (ho : Orthonormal ℂ fun j => (lp.single 2 (N j) (ψ j) : Fock d L))
    (D : ∀ j, Fin (N j) → Fin d → L2 d L (N j)) (hD : ∀ j, IsMomentum (ψ j : L2 d L (N j)) (D j)) :
    ∑ j, ENNReal.ofReal (Real.exp
        (-(localForm W m (ψ j : L2 d L (N j)) (ψ j : L2 d L (N j)) (D j) (D j)).re)) ≤
      ∑' i, ENNReal.ofReal (Real.exp (-lam i)) := by
  obtain ⟨c, hc⟩ := exists_fockBasis_of b
  have h1 (j : J) : ENNReal.ofReal (Real.exp
        (-(localForm W m (ψ j : L2 d L (N j)) (ψ j : L2 d L (N j)) (D j) (D j)).re)) ≤
      ∑' i, ENNReal.ofReal (‖⟪(lp.single 2 (N j) (ψ j) : Fock d L), c i⟫_ℂ‖ ^ 2) *
        ENNReal.ofReal (Real.exp (-lam i)) := by
    have hψ : ‖ψ j‖ = 1 := by
      have := ho.1 j
      rwa [lp.norm_single (by simp)] at this
    refine (exp_neg_form_le hβ W m (b (N j)) (fun k => lam ⟨N j, k⟩) (fun k => hb ⟨N j, k⟩) (ψ j) hψ
      (hD j)).trans ?_
    refine le_trans (le_of_eq ?_) (tsum_comp_le_tsum_of_injective
      (sigma_mk_injective (i := N j)) _)
    refine tsum_congr fun k => ?_
    rw [hc, inner_single, lp.single_apply_self, norm_inner_symm]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine _root_.tsum_le_tsum fun i => ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  have h2 : ∑ j, ‖⟪(lp.single 2 (N j) (ψ j) : Fock d L), c i⟫_ℂ‖ ^ 2 ≤ 1 := by
    have h := ho.sum_inner_products_le (c i) (s := Finset.univ)
    rwa [c.orthonormal.1 i, one_pow] at h
  have h3 : ENNReal.ofReal (∑ j, ‖⟪(lp.single 2 (N j) (ψ j) : Fock d L), c i⟫_ℂ‖ ^ 2) ≤ 1 :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h2
  exact (mul_le_mul_left h3 _).trans_eq (one_mul _)

end NYMomentum.L

end
