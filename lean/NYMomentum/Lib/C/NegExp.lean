module

public import NYMomentum.Defs.IsNegExp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Eigenbasis

/-!
# The bounded operator `e^{-A}` for a self-adjoint operator bounded below

For `A ≥ c` the unbounded spectral integral of `e^{-s}` is everywhere defined and equals a positive
bounded operator, which acts by `e^{-λ}` on eigenvectors. In an orthonormal eigenbasis its trace is
`∑ e^{-λ_i}`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.C

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- `e^{-A}` is unique. -/
theorem isNegExp_unique (hA : IsSelfAdjoint A) {B B' : H →L[ℂ] H} (h : IsNegExp A hA B)
    (h' : IsNegExp A hA B') : B = B' := by
  have h1 : B.toLinearMap.toPMap ⊤ = B'.toLinearMap.toPMap ⊤ := h.symm.trans h'
  ext x
  have h2 : (x, B x) ∈ (B.toLinearMap.toPMap ⊤).graph :=
    (LinearPMap.mem_graph_iff _).2 ⟨⟨x, trivial⟩, rfl, rfl⟩
  rw [h1] at h2
  obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 h2
  simp only at hy hy'
  rw [← hy', ← hy]; rfl

/-- The symbol `e^{-t max(s,c)}`. -/
@[expose] noncomputable def expSym (c t : ℝ) (ht : 0 ≤ t) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction (fun s => ((Real.exp (-(t * max s c)) : ℝ) : ℂ))
    (by fun_prop) (by
      refine ⟨Real.exp (-(t * c)), (Real.exp_pos _).le, fun s => ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)))

theorem expSym_apply (c t : ℝ) (ht : 0 ≤ t) (s : ℝ) :
    expSym c t ht s = ((Real.exp (-(t * max s c)) : ℝ) : ℂ) := by
  rw [expSym, TauCeti.BoundedBorelFunction.ofFunction_apply]

/-- For a semibounded operator `e^{-A}` is the bounded integral of the truncated symbol. -/
theorem isNegExp_integral (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : ∀ x : A.domain, c * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ) :
    IsNegExp A hA ((A.spectralPVM hA).integral (expSym c 1 zero_le_one)) := by
  have hae (x : H) : (fun s : ℝ => Complex.exp (-(s : ℂ))) =ᵐ[(A.spectralPVM hA).diag x]
      expSym c 1 zero_le_one := by
    filter_upwards [(A.spectralPVM hA).ae_diag_of_ae x ((hA.spectralPVM_ae_ge_iff c).2 hc)]
      with s hs
    rw [expSym_apply, max_eq_left hs, one_mul]; push_cast; rfl
  have hdom : ((A.spectralPVM hA).spectralIntegral (fun s : ℝ => Complex.exp (-(s : ℂ)))
      (by fun_prop)).domain = ⊤ := by
    rw [eq_top_iff]
    exact fun x _ => (A.spectralPVM hA).mem_spectralIntegral_domain_of_ae_eq_boundedBorelFunction
      (by fun_prop) (hae x)
  refine LinearPMap.ext hdom fun x hx _ => ?_
  exact (A.spectralPVM hA).spectralIntegral_apply_of_ae_eq_boundedBorelFunction (by fun_prop) (hae x)

/-- For a semibounded operator `e^{-A}` exists. -/
theorem exists_isNegExp (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : ∀ x : A.domain, c * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ) :
    ∃ B : H →L[ℂ] H, IsNegExp A hA B := ⟨_, isNegExp_integral hA hc⟩

/-- `e^{-A}` is positive. -/
theorem isPositive_of_isNegExp (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : ∀ x : A.domain, c * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ) {B : H →L[ℂ] H}
    (hB : IsNegExp A hA B) : B.IsPositive := by
  rw [isNegExp_unique hA hB (isNegExp_integral hA hc)]
  have h : expSym c 1 zero_le_one =
      star (expSym c (1 / 2) (by norm_num)) * expSym c (1 / 2) (by norm_num) := by
    ext s
    rw [mul_apply, TauCeti.BoundedBorelFunction.star_apply, expSym_apply, expSym_apply,
      RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  rw [h, map_mul, map_star]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

/-- `e^{-A}` acts by `e^{-r}` on an eigenvector with eigenvalue `r`. -/
theorem isNegExp_apply_eigenvector (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : ∀ x : A.domain, c * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ) {B : H →L[ℂ] H}
    (hB : IsNegExp A hA B) {x : H} (hx : x ∈ A.domain) {r : ℝ}
    (h : A ⟨x, hx⟩ = (r : ℂ) • x) : B x = ((Real.exp (-r) : ℝ) : ℂ) • x := by
  rw [isNegExp_unique hA hB (isNegExp_integral hA hc)]
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  have hr : c ≤ r := by
    have h1 := hc ⟨x, hx⟩
    rw [h, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K] at h1
    have h2 : c * ‖x‖ ^ 2 ≤ r * ‖x‖ ^ 2 := by
      refine h1.trans_eq ?_
      change ((r : ℂ) * ((‖x‖ : ℝ) : ℂ) ^ 2).re = _
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact le_of_mul_le_mul_right h2 (by positivity)
  have := LinearPMap.spectralPVM_integral_apply_of_apply_eq_smul hA (expSym c 1 zero_le_one)
    ⟨x, hx⟩ h
  rw [expSym_apply, max_eq_left hr, one_mul] at this
  exact this

/-- The trace of `e^{-A}` in an orthonormal eigenbasis. -/
theorem positiveTrace_isNegExp (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : ∀ x : A.domain, c * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ) {B : H →L[ℂ] H}
    (hB : IsNegExp A hA B) {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    B.positiveTrace = ∑' k, ENNReal.ofReal (Real.exp (-lam k)) := by
  rw [(isPositive_of_isNegExp hA hc hB).positiveTrace_eq_tsum b]
  refine tsum_congr fun k => ?_
  obtain ⟨hk, h⟩ := hb k
  rw [isNegExp_apply_eigenvector hA hc hB hk h, inner_smul_right, inner_self_eq_norm_sq_to_K,
    b.orthonormal.1 k]
  congr 1
  norm_num
  exact_mod_cast Complex.ofReal_re _

end NYMomentum.C

end
