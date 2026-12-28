module

public import NYMomentum.Lib.H.Pure
public import NYMomentum.Lib.H.Cutoff
public import NYMomentum.Defs.DensityMatrixProb

/-!
# States with finite exponential moments at a prescribed time

(tex 805-813) Evolve a normalized antisymmetric trigonometric polynomial backwards.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

theorem prob_of_isPure {Γ : DensityMatrix d L} {ψ : sector d L n} (h : IsPure Γ n ψ)
    (hψ : ‖ψ‖ = 1) : Γ.prob {n} = 1 := by
  have hs : (sectorProj d L {n}).adjoint = sectorProj d L {n} :=
    (isSelfAdjoint_starProjection (sectorSet d L {n})).adjoint_eq
  have e : Γ.op ∘L sectorProj d L {n} = InnerProductSpace.rankOne ℂ (lp.single 2 n ψ : Fock d L)
      (lp.single 2 n ψ) := by
    ext1 Ψ
    rw [ContinuousLinearMap.comp_apply, op_eq_rankOne h, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, ← ContinuousLinearMap.adjoint_inner_left, hs,
      B.sectorProj_singleton, lp.single_apply_self]
  rw [DensityMatrix.prob, e, ContinuousLinearMap.trace_rankOne, B.inner_single,
    lp.single_apply_self, inner_self_eq_norm_sq_to_K, hψ]
  simp

/-- The exponential norm of a trigonometric polynomial is finite. -/
theorem IsTrig.expNormSq_lt_top {ψ : sector d L n} (h : IsTrig ψ) (a : ℝ) :
    expNormSq a (ψ : L2 d L n) < ∞ := by
  obtain ⟨M₀, h⟩ := h
  rw [expNormSq, tsum_eq_sum (s := (finite_modeSet (L := L) M₀).toFinset) fun K hK => by
    rw [h K (by simpa using hK)]; simp]
  exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top

theorem prescribe (hd : 1 ≤ d) (W : Interaction d R) (n : ℕ) (t : ℝ) :
    ∃ Γ : DensityMatrix d L, Γ.prob {n} = 1 ∧ ∀ a > 0, (Γ.evolve W t).M a < ∞ := by
  obtain ⟨f, hf, hT⟩ := exists_unit_isTrig hd L n
  have h1 : ‖sectorPropagator W n (-t) f‖ = 1 := by rw [norm_sectorPropagator, hf]
  obtain ⟨Γ, hΓ⟩ := exists_isPure _ h1
  refine ⟨Γ, prob_of_isPure hΓ h1, fun a _ => ?_⟩
  have h2 := isPure_evolve hΓ W t
  rw [← sectorPropagator_add, add_neg_cancel, sectorPropagator_zero] at h2
  rw [M_of_isPure h2]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hT.expNormSq_lt_top a)

end NYMomentum.H

end
