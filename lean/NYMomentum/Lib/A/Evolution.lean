module

public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.Propagator

/-!
# The propagator is a unitary group; conjugation preserves density matrices
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.A

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- Group law of the propagator. -/
theorem propagator_add (W : Interaction d R) (s t : ℝ) :
    propagator (L := L) W (s + t) = propagator W s ∘L propagator W t := by
  rw [propagator, neg_add, TauCeti.BoundedBorelFunction.expSymbol_add, map_mul]
  rfl

/-- The propagator at time zero is the identity. -/
theorem propagator_zero (W : Interaction d R) :
    propagator (L := L) W 0 = ContinuousLinearMap.id ℂ (Fock d L) := by
  rw [propagator, neg_zero, TauCeti.BoundedBorelFunction.expSymbol_zero, map_one]
  rfl

/-- The adjoint of the propagator is the backward propagator. -/
theorem adjoint_propagator (W : Interaction d R) (t : ℝ) :
    (propagator (L := L) W t).adjoint = propagator W (-t) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, propagator, ← map_star,
    TauCeti.BoundedBorelFunction.star_expSymbol]
  rfl

/-- The backward propagator is a left inverse. -/
theorem propagator_neg_comp (W : Interaction d R) (t : ℝ) :
    propagator (L := L) W (-t) ∘L propagator W t = ContinuousLinearMap.id ℂ (Fock d L) := by
  rw [← propagator_add, neg_add_cancel, propagator_zero]

/-- The propagator is isometric. -/
theorem norm_propagator_apply (W : Interaction d R) (t : ℝ) (Ψ : Fock d L) :
    ‖propagator W t Ψ‖ = ‖Ψ‖ := by
  have h : ⟪propagator W t Ψ, propagator W t Ψ⟫_ℂ = ⟪Ψ, Ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_propagator]
    exact congrArg (fun Φ => ⟪Ψ, Φ⟫_ℂ) (DFunLike.congr_fun (propagator_neg_comp W t) Ψ)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

/-- The propagator is strongly continuous in time. -/
theorem continuous_propagator_apply (W : Interaction d R) (Ψ : Fock d L) :
    Continuous fun t => propagator W t Ψ :=
  (((hamiltonian W L).spectralPVM (isSelfAdjoint_hamiltonian W)).continuous_integral_expSymbol_apply
    Ψ).comp continuous_neg

/-- Conjugation of a positive operator by a unitary preserves positivity and the positive trace. -/
theorem conj_isPositive_positiveTrace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Γ U : H →L[ℂ] H} (hΓ : Γ.IsPositive)
    (hU : U.adjoint ∘L U = ContinuousLinearMap.id ℂ H) :
    (U ∘L Γ ∘L U.adjoint).IsPositive ∧
      (U ∘L Γ ∘L U.adjoint).positiveTrace = Γ.positiveTrace := by
  refine ⟨hΓ.conj_adjoint U, ?_⟩
  obtain ⟨S, rfl⟩ := ContinuousLinearMap.isPositive_iff_exists_eq_adjoint_comp_self.1 hΓ
  have h1 : U ∘L (S.adjoint ∘L S) ∘L U.adjoint =
      (S ∘L U.adjoint).adjoint ∘L (S ∘L U.adjoint) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    rfl
  have h2 : (S ∘L U.adjoint) ∘L (S ∘L U.adjoint).adjoint = S ∘L S.adjoint := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    ext x
    exact congrArg S (DFunLike.congr_fun hU (S.adjoint x))
  rw [h1, ContinuousLinearMap.positiveTrace_adjoint_comp_self_eq_positiveTrace_self_comp_adjoint,
    h2, ContinuousLinearMap.positiveTrace_adjoint_comp_self_eq_positiveTrace_self_comp_adjoint]

/-- The evolved operator is positive with positive trace one. -/
theorem evolve_isPositive_positiveTrace (W : Interaction d R) (Γ : DensityMatrix d L) (t : ℝ) :
    ((propagator W t) ∘L Γ.op ∘L (propagator W (-t))).IsPositive ∧
    ((propagator W t) ∘L Γ.op ∘L (propagator W (-t))).positiveTrace = 1 := by
  have h := conj_isPositive_positiveTrace (U := propagator W t) Γ.pos
    (by rw [adjoint_propagator, propagator_neg_comp])
  rw [adjoint_propagator, Γ.trace_one] at h
  exact h

end NYMomentum.A

end
