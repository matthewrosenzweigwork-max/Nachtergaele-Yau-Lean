module

public import NYMomentum.Lib.B.Antisymm

/-!
# Annihilation and creation between neighbouring sectors

`annS f : ⋀ⁿ⁺¹ → ⋀ⁿ` and `creS f : ⋀ⁿ → ⋀ⁿ⁺¹`, their adjointness, the canonical anticommutation
relations and the bounds `‖annS f‖ ≤ ‖f‖`, `‖creS f‖ ≤ ‖f‖`, uniform in `n`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Annihilation `√(n+1) ∫ conj f(x) Ψ(x, ·) dx` between sectors. -/
def annS (n : ℕ) (f : H1 d L) : sector d L (n + 1) →L[ℂ] sector d L n :=
  (Real.sqrt (n + 1) : ℂ) • ((contr f ∘L (sector d L (n + 1)).subtypeL).codRestrict _
    fun Ψ => contr_mem f Ψ.2)

/-- Creation `(n+1)^{-1/2} ∑ⱼ (-1)^j f(xⱼ) φ(x without xⱼ)` between sectors. -/
def creS (n : ℕ) (f : H1 d L) : sector d L n →L[ℂ] sector d L (n + 1) :=
  ((Real.sqrt (n + 1) : ℂ)⁻¹) • ((alt f ∘L (sector d L n).subtypeL).codRestrict _
    fun φ => alt_mem f φ.2)

/-- The annihilation operator in terms of the contraction. -/
theorem coe_annS (f : H1 d L) (Ψ : sector d L (n + 1)) :
    (annS n f Ψ : L2 d L n) = (Real.sqrt (n + 1) : ℂ) • contr f (Ψ : L2 d L (n + 1)) := rfl

/-- The creation operator in terms of the alternating insertion. -/
theorem coe_creS (f : H1 d L) (φ : sector d L n) :
    (creS n f φ : L2 d L (n + 1)) = ((Real.sqrt (n + 1) : ℂ)⁻¹) • alt f (φ : L2 d L n) := rfl

/-- `√(n+1)` is nonzero. -/
theorem sqrt_ne (n : ℕ) : (Real.sqrt (n + 1) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'

/-- `√(n+1)² = n+1`. -/
theorem sqrt_mul (n : ℕ) : (Real.sqrt (n + 1) : ℂ) * (Real.sqrt (n + 1) : ℂ) = n + 1 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

/-- Creation is the adjoint of annihilation. -/
theorem inner_creS (f : H1 d L) (φ : sector d L n) (Ψ : sector d L (n + 1)) :
    ⟪creS n f φ, Ψ⟫_ℂ = ⟪φ, annS n f Ψ⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_creS, coe_annS, inner_smul_left,
    inner_smul_right, inner_alt f _ Ψ.2, ← sqrt_mul, map_inv₀, Complex.conj_ofReal, ← mul_assoc,
    ← mul_assoc, inv_mul_cancel₀ (sqrt_ne n), one_mul]

/-- `creS f` as the Hilbert space adjoint. -/
theorem adjoint_annS (f : H1 d L) : (annS n f).adjoint = creS n f := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 (fun φ Ψ => inner_creS f φ Ψ) |>.symm

/-- CAR in the vacuum sector. -/
theorem annS_creS_zero (f g : H1 d L) (φ : sector d L 0) :
    annS 0 g (creS 0 f φ) = ⟪g, f⟫_ℂ • φ := by
  refine Subtype.ext ?_
  rw [coe_annS, coe_creS, alt_apply]
  simp [contr_ins_zero]

/-- CAR `{a(g), a(f)*} = ⟪g, f⟫` on the `(n+1)`-sector. -/
theorem annS_creS (f g : H1 d L) (φ : sector d L (n + 1)) :
    annS (n + 1) g (creS (n + 1) f φ) + creS n f (annS n g φ) = ⟪g, f⟫_ℂ • φ := by
  refine Subtype.ext ?_
  rw [Submodule.coe_add, coe_annS, coe_creS, coe_creS, coe_annS, map_smul, map_smul, smul_smul,
    smul_smul, mul_inv_cancel₀ (sqrt_ne _), inv_mul_cancel₀ (sqrt_ne _), one_smul, one_smul,
    alt_apply, alt_apply, Fin.sum_univ_succ, map_add, map_sum]
  simp only [map_smul, contr_ins_succ, contr_ins_zero, Fin.val_succ, pow_succ]
  simp

/-- `{a(g), a(f)} = 0` between sectors. -/
theorem annS_annS (f g : H1 d L) (Ψ : sector d L (n + 2)) :
    annS n g (annS (n + 1) f Ψ) + annS n f (annS (n + 1) g Ψ) = 0 := by
  refine Subtype.ext ?_
  rw [Submodule.coe_add, coe_annS, coe_annS, coe_annS, coe_annS, map_smul, map_smul,
    contr_contr f g Ψ.2]
  simp

/-- Uniform bound for the creation operator. -/
theorem norm_creS_le (f : H1 d L) (φ : sector d L n) : ‖creS n f φ‖ ≤ ‖f‖ * ‖φ‖ := by
  have key : ‖creS n f φ‖ ^ 2 ≤ (‖f‖ * ‖φ‖) ^ 2 := by
    have h0 : ((‖creS n f φ‖ ^ 2 : ℝ) : ℂ) = ⟪φ, annS n f (creS n f φ)⟫_ℂ := by
      rw [← inner_creS, inner_self_eq_norm_sq_to_K]; norm_cast
    have hf : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hφ : ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hs : ⟪φ, ⟪f, f⟫_ℂ • φ⟫_ℂ = ⟪f, f⟫_ℂ * ⟪φ, φ⟫_ℂ := by
      rw [Submodule.coe_inner, Submodule.coe_inner, Submodule.coe_smul, inner_smul_right]
    cases n with
    | zero =>
      rw [annS_creS_zero, hs, hf, hφ, ← Complex.ofReal_mul] at h0
      rw [Complex.ofReal_injective h0, mul_pow]
    | succ m =>
      rw [eq_sub_of_add_eq (annS_creS f f φ), inner_sub_right, hs, hf, hφ,
        ← inner_conj_symm φ, inner_creS, inner_self_eq_norm_sq_to_K] at h0
      have h1 : ‖creS (m + 1) f φ‖ ^ 2 = ‖f‖ ^ 2 * ‖φ‖ ^ 2 - ‖annS m f φ‖ ^ 2 := by
        apply Complex.ofReal_injective
        rw [h0]
        simp
      rw [h1, mul_pow]
      nlinarith [sq_nonneg ‖annS m f φ‖]
  exact le_of_sq_le_sq key (by positivity)

/-- Uniform bound for the annihilation operator. -/
theorem norm_annS_le (f : H1 d L) (Ψ : sector d L (n + 1)) : ‖annS n f Ψ‖ ≤ ‖f‖ * ‖Ψ‖ := by
  have h1 : ‖(creS n f : sector d L n →L[ℂ] sector d L (n + 1))‖ ≤ ‖f‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_creS_le f)
  rw [← adjoint_annS, LinearIsometryEquiv.norm_map] at h1
  exact (annS n f).le_of_opNorm_le h1 Ψ

end NYMomentum.B

end
