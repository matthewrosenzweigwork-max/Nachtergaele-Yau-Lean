module

public import NYMomentum.Lib.C.GaussSum
public import NYMomentum.Lib.C.NegExp

/-!
# Peierls' inequality for the operator of the local form

The operator of the local form is bounded below by `β_*/4 · ∑ p² - C`. With Jensen's inequality in
Fourier space for the vectors of an orthonormal eigenbasis `b`, the trace of `e^{-K_n}` is at most
`e^C ∑_k ∑_K |b̂_k(K)|² e^{-β_*/4 · ∑ p²}`, and Bessel's inequality bounds the last double sum by a
Gaussian sum.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- The operator of the local form is bounded below by the kinetic energy. -/
theorem exists_localK_lower (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ C₀ : ℝ, ∀ u : (localK W m n).domain, ∃ S : ℝ, 0 ≤ S ∧
      HasSum (fun K => sqMom L K * ‖coeff ((u : sector d L n) : L2 d L n) K‖ ^ 2) S ∧
      βs / 4 * S - C₀ * ‖(u : sector d L n)‖ ^ 2 ≤
        RCLike.re ⟪localK W m n u, (u : sector d L n)⟫_ℂ := by
  obtain ⟨C, hC⟩ := m.bdd
  obtain ⟨CV, -, hV⟩ := exists_symV_bound W m n
  refine ⟨(d * (C ^ 2 / βs) + |C|) * n + CV, fun u => ?_⟩
  have hu : ((u : sector d L n), localK W m n u) ∈ localGraph W m n := by
    rw [← graph_formOp W m n, ← localK_eq_formOp W m n]
    exact LinearPMap.mem_graph _ u
  obtain ⟨D, hD, h⟩ := hu
  have h1 := h (u : sector d L n) D hD
  refine ⟨∑ j, ∑ i, ‖D j i‖ ^ 2, by positivity, ?_, ?_⟩
  · have h2 : HasSum (fun K => ∑ j, ∑ i, ‖coeff (D j i) K‖ ^ 2) (∑ j, ∑ i, ‖D j i‖ ^ 2) :=
      hasSum_sum fun j _ => hasSum_sum fun i _ => hasSum_norm_coeff_sq _
    refine h2.congr_fun fun K => ?_
    rw [sqMom, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hD j i K, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · have h3 := lower_bound hβ W m hC ((u : sector d L n) : L2 d L n) D
    have h4 := (abs_le.1 (hV ((u : sector d L n) : L2 d L n))).1
    have h5 : (localForm W m ((u : sector d L n) : L2 d L n) ((u : sector d L n) : L2 d L n) D D).re =
        RCLike.re ⟪localK W m n u, (u : sector d L n)⟫_ℂ := by
      rw [inner_re_symm]; exact congrArg Complex.re h1
    rw [← h5]
    rw [Submodule.norm_coe] at h3 h4
    linarith

/-- Jensen's inequality for `e^{-a t}` and a discrete probability distribution. -/
theorem exp_neg_le_tsum {ι : Type*} {w t : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : HasSum w 1)
    (ht : ∀ i, 0 ≤ t i) {S : ℝ} (hS : HasSum (fun i => t i * w i) S) {a : ℝ} (ha : 0 ≤ a) :
    Summable (fun i => w i * Real.exp (-(a * t i))) ∧
      Real.exp (-(a * S)) ≤ ∑' i, w i * Real.exp (-(a * t i)) := by
  have hsum : Summable (fun i => w i * Real.exp (-(a * t i))) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (Real.exp_pos _).le) (fun i => ?_)
      h1.summable
    refine mul_le_of_le_one_right (hw i) (Real.exp_le_one_iff.2 ?_)
    exact neg_nonpos.2 (mul_nonneg ha (ht i))
  refine ⟨hsum, ?_⟩
  have h2 : HasSum (fun i => Real.exp (-(a * S)) * ((1 + a * S) * w i - a * (t i * w i)))
      (Real.exp (-(a * S)) * ((1 + a * S) * 1 - a * S)) :=
    ((h1.mul_left _).sub (hS.mul_left _)).mul_left _
  have h3 := hasSum_le (fun i => ?_) h2 hsum.hasSum
  · calc _ = Real.exp (-(a * S)) * ((1 + a * S) * 1 - a * S) := by ring
      _ ≤ _ := h3
  · have h4 := Real.add_one_le_exp (a * S - a * t i)
    have h5 : Real.exp (-(a * t i)) = Real.exp (-(a * S)) * Real.exp (a * S - a * t i) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (hw i) (Real.exp_pos (-(a * S))).le)
    calc _ = w i * Real.exp (-(a * S)) * (a * S - a * t i + 1) := by ring
      _ ≤ _ := h6
      _ = _ := by ring

/-- The Gaussian weight of an orthonormal basis of the sector. -/
@[expose] noncomputable def gaussWeight {κ : Type*} (b : HilbertBasis κ ℂ (sector d L n)) (a : ℝ) :
    ℝ≥0∞ :=
  ∑' k, ∑' K, ENNReal.ofReal (‖coeff (b k : L2 d L n) K‖ ^ 2 * Real.exp (-(a * sqMom L K)))

/-- Bessel's inequality bounds the Gaussian weight. -/
theorem gaussWeight_lt_top {κ : Type*} (b : HilbertBasis κ ℂ (sector d L n)) {a : ℝ} (ha : 0 < a) :
    gaussWeight b a < ∞ := by
  have ho : Orthonormal ℂ fun k => (b k : L2 d L n) :=
    b.orthonormal.comp_linearIsometry (sector d L n).subtypeₗᵢ
  have h (K : Fin n → Mode d) : ∑' k, ENNReal.ofReal
      (‖coeff (b k : L2 d L n) K‖ ^ 2 * Real.exp (-(a * sqMom L K))) ≤
      ENNReal.ofReal (Real.exp (-(a * sqMom L K))) := by
    have h1 (k : κ) : ‖coeff (b k : L2 d L n) K‖ = ‖⟪(b k : L2 d L n), planeBasis d L n K⟫_ℂ‖ := by
      rw [norm_inner_symm, inner_planeBasis]
    have h2 := ho.tsum_inner_products_le (x := planeBasis d L n K)
    have h3 := ho.inner_products_summable (x := planeBasis d L n K)
    rw [(planeBasis d L n).orthonormal.1 K, one_pow] at h2
    simp only [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (h3.mul_right _), tsum_mul_right]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (Real.exp_pos _).le h2)
  rw [gaussWeight, tsum_comm]
  refine (tsum_le_tsum h).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun K => (Real.exp_pos _).le) (summable_exp_sqMom ha)]
  exact ENNReal.ofReal_lt_top

/-- `K_n` is bounded below, and the trace of `e^{-K_n}` is at most a constant times the Gaussian
weight of an eigenbasis. -/
theorem exists_trace_bound (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ)
    (hA : IsSelfAdjoint (localK W m n)) :
    ∃ C₀ : ℝ, (∀ u : (localK W m n).domain, -C₀ * ‖(u : sector d L n)‖ ^ 2 ≤
        RCLike.re ⟪localK W m n u, (u : sector d L n)⟫_ℂ) ∧
      ∃ (κ : Type) (b : HilbertBasis κ ℂ (sector d L n)),
        ∀ B : sector d L n →L[ℂ] sector d L n, IsNegExp (localK W m n) hA B →
          B.positiveTrace ≤ ENNReal.ofReal (Real.exp C₀) * gaussWeight b (βs / 4) := by
  obtain ⟨C₀, hC₀⟩ := exists_localK_lower hβ W m n
  have hlow (u : (localK W m n).domain) : -C₀ * ‖(u : sector d L n)‖ ^ 2 ≤
      RCLike.re ⟪localK W m n u, (u : sector d L n)⟫_ℂ := by
    obtain ⟨S, hS, -, h⟩ := hC₀ u
    have : 0 ≤ βs / 4 * S := by positivity
    linarith
  have hcr : (localK W m n).HasCompactResolvent := by
    rw [localK_eq_formOp]; exact hasCompactResolvent_formOp hβ W m n
  obtain ⟨κ, b, lam, hb⟩ :=
    hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcr
  refine ⟨C₀, hlow, κ, b, fun B hB => ?_⟩
  rw [positiveTrace_isNegExp hA hlow hB b lam hb, gaussWeight, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  obtain ⟨hk, h⟩ := hb k
  obtain ⟨S, hS, hsum, hle⟩ := hC₀ ⟨b k, hk⟩
  have hn : ‖b k‖ = 1 := b.orthonormal.1 k
  have hlam : βs / 4 * S - C₀ ≤ lam k := by
    rw [h, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K] at hle
    simp only [hn] at hle
    simpa using hle
  have hw : HasSum (fun K => ‖coeff (b k : L2 d L n) K‖ ^ 2) 1 := by
    have h2 := hasSum_norm_coeff_sq (b k : L2 d L n)
    rwa [Submodule.norm_coe, hn, one_pow] at h2
  obtain ⟨h3, h4⟩ := exp_neg_le_tsum (fun K => sq_nonneg _) hw (fun K => sqMom_nonneg (L := L) K)
    hsum (a := βs / 4) (by positivity)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun K => by positivity) h3,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.exp (-lam k) ≤ Real.exp C₀ * Real.exp (-(βs / 4 * S)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le

end NYMomentum.C

end
