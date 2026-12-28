module

public import NYMomentum.Lib.I.BoxFourier
public import NYMomentum.Lib.I.OneParticle
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The literal momentum integral is the expected particle number

`(2π)^{-d} ∫ ⟪u_p, γ u_p⟫ dp = Tr γ = ∑_k N_k`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- A positive operator has a self-adjoint square root. -/
theorem exists_sqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : T.IsPositive) :
    ∃ S : H →L[ℂ] H, S.adjoint = S ∧ T = S ∘L S := by
  have h0 : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.2 hT
  refine ⟨CFC.sqrt T, ?_, (CFC.sqrt_mul_sqrt_self T h0).symm⟩
  exact ((CFC.sqrt_nonneg T).isSelfAdjoint).adjoint_eq

theorem re_inner_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →L[ℂ] H} (hS : S.adjoint = S) (x : H) :
    (⟪x, (S ∘L S) x⟫_ℂ).re = ‖S x‖ ^ 2 := by
  have h : ⟪x, (S ∘L S) x⟫_ℂ = ⟪S x, S x⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hS]
  rw [h, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The occupation numbers in terms of `γ`. -/
theorem N_eq_re_inner {Γ : DensityMatrix d L} {γ : H1 d L →L[ℂ] H1 d L}
    (hγ : IsOneParticle Γ γ) (k : Mode d) : Γ.N k = (⟪pw L k, γ (pw L k)⟫_ℂ).re := by
  rw [hγ (pw L k) (pw L k)]
  rfl

/-- `Tr γ = ∑_k N_k`. -/
theorem positiveTrace_oneParticle {Γ : DensityMatrix d L} {γ : H1 d L →L[ℂ] H1 d L}
    (hγ : IsOneParticle Γ γ) : γ.positiveTrace = ∑' k : Mode d, ENNReal.ofReal (Γ.N k) := by
  rw [(oneParticle_isPositive hγ).positiveTrace_eq_tsum (A.torusBasis d L)]
  refine tsum_congr fun k => ?_
  rw [N_eq_re_inner hγ, pw_eq]
  rfl

/-- The Plancherel identity of the remark on the literal reading. -/
theorem literal_plancherel {γ : H1 d L →L[ℂ] H1 d L} (hγ : γ.IsPositive)
    (u : Space d → H1 d L) (hu : ∀ p, (u p : Torus d L → ℂ) =ᵐ[volume] boxWave L p) :
    ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) * ∫⁻ p, ENNReal.ofReal (⟪u p, γ (u p)⟫_ℂ).re =
      γ.positiveTrace := by
  obtain ⟨S, hS, rfl⟩ := exists_sqrt hγ
  have hp : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  set b := A.torusBasis d L
  have h1 (p : Space d) : ENNReal.ofReal (⟪u p, (S ∘L S) (u p)⟫_ℂ).re =
      ∑' k, ENNReal.ofReal (‖⟪u p, S (b k)⟫_ℂ‖ ^ 2) := by
    rw [re_inner_sq hS]
    have h := Complex.hasSum_re (b.hasSum_inner_mul_inner (S (u p)) (S (u p)))
    have h1 (i : Mode d) : (⟪S (u p), b i⟫_ℂ * ⟪b i, S (u p)⟫_ℂ).re = ‖⟪u p, S (b i)⟫_ℂ‖ ^ 2 := by
      rw [← inner_conj_symm (b i) (S (u p)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
      nth_rw 1 [← hS]
      rw [ContinuousLinearMap.adjoint_inner_left]
    have h2 : (⟪S (u p), S (u p)⟫_ℂ).re = ‖S (u p)‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    simp only [h1, h2] at h
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable]
  simp only [h1]
  have hc (k : Mode d) := continuous_inner_boxWave u hu (S (b k))
  have hm (k : Mode d) : AEMeasurable (fun p => ENNReal.ofReal (‖⟪u p, S (b k)⟫_ℂ‖ ^ 2)) volume :=
    ((hc k).norm.pow 2).measurable.ennreal_ofReal.aemeasurable
  rw [lintegral_tsum hm, hγ.positiveTrace_eq_tsum b]
  simp only [lintegral_inner_boxWave u hu]
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]
  exact tsum_congr fun k => by rw [← re_inner_sq hS]; rfl

end NYMomentum.I

end
