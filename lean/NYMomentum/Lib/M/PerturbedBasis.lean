module

public import NYMomentum.Lib.G.Block

/-!
# Eigenbasis of a bounded perturbation of an operator with compact resolvent

Let `S` be compact, self-adjoint and injective, `V` bounded and self-adjoint, and `‖S V S‖ < 1`. The
operator `S⁻² + V` has an orthonormal eigenbasis with eigenvalues `μ_j⁻¹ → ∞`. The eigenvalue equation is
written as `μ b = S² (b - μ V b)`.
-/

open Filter Topology
open scoped InnerProductSpace

public section

namespace NYMomentum.M

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The eigenvalues of a compact operator in an orthonormal basis tend to zero. -/
theorem tendsto_eigenvalues {A : H →L[ℂ] H} (hA : IsCompactOperator A) {κ : Type*}
    (b : HilbertBasis κ ℂ H) (r : κ → ℝ) (hb : ∀ i, A (b i) = (r i : ℂ) • b i) :
    Tendsto r cofinite (𝓝 0) := by
  have h : Tendsto (fun i => (r i : ℂ)) cofinite (𝓝 0) :=
    hA.tendsto_cofinite_of_orthonormal (T := (A : H →ₗ[ℂ] H)) b.orthonormal hb
  have h2 := (Complex.continuous_re.tendsto 0).comp h
  exact h2

/-- **The eigenbasis of `S⁻² + V`.** -/
theorem exists_perturbed_eigenbasis (S V : H →L[ℂ] H) (hS : IsCompactOperator S)
    (hSs : ∀ x y, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ) (hVs : ∀ x y, ⟪V x, y⟫_ℂ = ⟪x, V y⟫_ℂ)
    (hSi : ∀ x, S x = 0 → x = 0) {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (hB : ∀ x, ‖S (V (S x))‖ ≤ q * ‖x‖)
    (hinf : ∀ {κ : Type u} (_ : HilbertBasis κ ℂ H), Infinite κ) :
    ∃ (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ), (∀ j, 0 < μ j) ∧ Tendsto μ atTop (𝓝 0) ∧
      ∀ j, (μ j : ℂ) • b j = S (S (b j - (μ j : ℂ) • V (b j))) := by
  set B : H →L[ℂ] H := S ∘L V ∘L S with hBdef
  have hBn : ‖-B‖ < 1 := by
    rw [norm_neg]
    exact (B.opNorm_le_bound hq0 hB).trans_lt hq
  set X : H →L[ℂ] H := (((Units.oneSub (-B) hBn)⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) with hX
  have hX1 (x : H) : X x + S (V (S (X x))) = x := by
    have h1 : ((Units.oneSub (-B) hBn : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * X = 1 :=
      Units.mul_inv _
    have h2 := congrArg (fun T : H →L[ℂ] H => T x) h1
    rw [Units.val_oneSub, sub_neg_eq_add] at h2
    exact h2
  have hBs (x y : H) : ⟪S (V (S x)), y⟫_ℂ = ⟪x, S (V (S y))⟫_ℂ := by rw [hSs, hVs, hSs]
  have hXs (x y : H) : ⟪X x, y⟫_ℂ = ⟪x, X y⟫_ℂ := by
    calc ⟪X x, y⟫_ℂ = ⟪X x, X y + S (V (S (X y)))⟫_ℂ := by rw [hX1]
      _ = ⟪X x + S (V (S (X x))), X y⟫_ℂ := by rw [inner_add_right, inner_add_left, hBs]
      _ = _ := by rw [hX1]
  have hXp (x : H) : (1 - q) * ‖X x‖ ^ 2 ≤ (⟪X x, x⟫_ℂ).re := by
    have h1 : (⟪X x, x⟫_ℂ).re = ‖X x‖ ^ 2 + (⟪X x, S (V (S (X x)))⟫_ℂ).re := by
      conv_lhs => rw [← hX1 x]
      rw [inner_add_right, Complex.add_re, hX1, inner_self_eq_norm_sq_to_K]
      congr 1
      exact_mod_cast rfl
    have h2 : |(⟪X x, S (V (S (X x)))⟫_ℂ).re| ≤ ‖X x‖ * (q * ‖X x‖) :=
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by gcongr; exact hB _))
    have h3 := (abs_le.1 h2).1
    rw [h1]
    nlinarith
  set A : H →L[ℂ] H := S ∘L X ∘L S with hA
  have hAp : A.IsPositive := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · change ⟪S (X (S x)), y⟫_ℂ = ⟪x, S (X (S y))⟫_ℂ
      rw [hSs, hXs, hSs]
    · change 0 ≤ (⟪S (X (S x)), x⟫_ℂ).re
      rw [hSs]
      have : 0 ≤ 1 - q := by linarith
      exact le_trans (by positivity) (hXp (S x))
  have hAc : IsCompactOperator A := hS.comp_clm (X ∘L S)
  obtain ⟨κ, b, r, hr, hb⟩ := G.exists_eigenbasis hAp hAc
  have hXi (x : H) (h : X x = 0) : x = 0 := by
    have h1 := hX1 x
    rw [h] at h1
    simpa using h1.symm
  have hpos (i : κ) : 0 < r i := by
    refine lt_of_le_of_ne (hr i) fun h => ?_
    have h1 : S (X (S (b i))) = 0 := by
      have h2 := hb i
      rw [← h, Complex.ofReal_zero, zero_smul] at h2
      exact h2
    have h3 : b i = 0 := hSi _ (hXi _ (hSi _ h1))
    have h4 := b.orthonormal.1 i
    rw [h3, norm_zero] at h4
    exact zero_ne_one h4
  have ht := tendsto_eigenvalues hAc b r hb
  have hκ : Infinite κ := hinf b
  have hcount : Countable κ := by
    have h1 (n : ℕ) : {i | (1 : ℝ) / (n + 1) ≤ r i}.Finite := by
      have h2 := ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (n + 1) by positivity))
      refine h2.subset fun i hi => ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hi ⊢
      exact hi
    rw [← Set.countable_univ_iff]
    refine (Set.countable_iUnion fun n => (h1 n).countable).mono fun i _ => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos i)
    exact Set.mem_iUnion.2 ⟨n, hn.le⟩
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := κ) (β := ℕ)
  refine ⟨b.reindex e, r ∘ e.symm, fun j => hpos _, ?_, fun j => ?_⟩
  · rw [← Nat.cofinite_eq_atTop]
    exact ht.comp e.symm.injective.tendsto_cofinite
  · rw [HilbertBasis.reindex_apply, Function.comp_apply]
    set i := e.symm j
    have h1 : S (X (S (b i))) = (r i : ℂ) • b i := hb i
    have h2 := hX1 (S (b i))
    rw [h1, map_smul, map_smul] at h2
    have h3 : X (S (b i)) = S (b i - (r i : ℂ) • V (b i)) := by
      rw [map_sub, map_smul]
      exact eq_sub_of_add_eq h2
    rw [← h3, h1]

end NYMomentum.M

end
