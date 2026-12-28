module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Functional calculus of a restricted self-adjoint operator

If a linear isometry `J` intertwines a self-adjoint operator `B` with a self-adjoint operator `A`,
then it intertwines all bounded Borel functions of them: `f(A) J = J f(B)`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.A

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {A : H →ₗ.[ℂ] H} {B : H' →ₗ.[ℂ] H'}

/-- The diagonal spectral measures agree along an intertwining isometry. -/
theorem diag_spectralPVM_isometry (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H' →ₗᵢ[ℂ] H) (hJ : B.Intertwines A J.toContinuousLinearMap) (ξ : H') :
    (A.spectralPVM hA).diag (J ξ) = (B.spectralPVM hB).diag ξ := by
  refine Measure.ext_of_resolventTransform fun z hz => ?_
  have hzA := hA.mem_continuousResolventSet_of_im_ne_zero hz.ne'
  have hzB := hB.mem_continuousResolventSet_of_im_ne_zero hz.ne'
  have h := DFunLike.congr_fun ((LinearPMap.intertwines_iff_comp_resolvent_eq hzB hzA).1 hJ) ξ
  change J (B.resolvent z ξ) = A.resolvent z (J ξ) at h
  rw [← hA.neg_inner_resolvent_apply_eq_resolventTransform hzA,
    ← hB.neg_inner_resolvent_apply_eq_resolventTransform hzB, ← h, J.inner_map_map]

/-- **Bounded Borel functions along an intertwining isometry**: `f(A) J = J f(B)`. -/
theorem integral_spectralPVM_isometry (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H' →ₗᵢ[ℂ] H) (hJ : B.Intertwines A J.toContinuousLinearMap)
    (f : TauCeti.BoundedBorelFunction ℝ) (ξ : H') :
    (A.spectralPVM hA).integral f (J ξ) = J ((B.spectralPVM hB).integral f ξ) := by
  set S := (A.spectralPVM hA).integral f
  set T := (B.spectralPVM hB).integral f
  -- The compression of `f(A)` is `f(B)`, by polarization.
  have hdiag : ∀ η : H', ⟪J η, S (J η)⟫_ℂ = ⟪η, T η⟫_ℂ := fun η => by
    rw [← TauCeti.ProjValMeasure.integral_diag_eq_inner_integral,
      ← TauCeti.ProjValMeasure.integral_diag_eq_inner_integral,
      diag_spectralPVM_isometry hA hB J hJ]
  have hcomp : J.toContinuousLinearMap.adjoint ∘L S ∘L J.toContinuousLinearMap = T := by
    apply ContinuousLinearMap.coe_injective
    refine (ext_inner_map _ _).1 fun η => ?_
    have h := congrArg conj (hdiag η)
    rw [inner_conj_symm, inner_conj_symm] at h
    refine Eq.trans ?_ h
    exact ContinuousLinearMap.adjoint_inner_left J.toContinuousLinearMap η (S (J η))
  -- Both sides have the same norm and the right inner product.
  have hnorm : ‖S (J ξ)‖ ^ 2 = ‖T ξ‖ ^ 2 := by
    rw [TauCeti.ProjValMeasure.norm_sq_integral_apply,
      TauCeti.ProjValMeasure.norm_sq_integral_apply, diag_spectralPVM_isometry hA hB J hJ]
  have hin : ⟪J (T ξ), S (J ξ)⟫_ℂ = ⟪T ξ, T ξ⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right J.toContinuousLinearMap (T ξ) (S (J ξ))).symm.trans
      (congrArg (fun v => ⟪T ξ, v⟫_ℂ) (DFunLike.congr_fun hcomp ξ))
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, @norm_sub_sq ℂ, ← inner_re_symm, hin,
    inner_self_eq_norm_sq, J.norm_map, hnorm]
  ring

end NYMomentum.A

end
