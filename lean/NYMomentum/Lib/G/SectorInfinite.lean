module

public import NYMomentum.Lib.C.SectorCoeff
public import NYMomentum.Lib.A.SectorPerm
public import NYMomentum.Lib.G.Evolve

/-!
# The sectors are infinite dimensional

For `d ≥ 1` and `n ≥ 1` every Hilbert basis of the `n`-particle sector is infinite: the antisymmetrized
plane waves with disjoint sets of modes are linearly independent.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Fourier coefficients of an antisymmetrized plane wave. -/
theorem coeff_antisymm_planeBasis (K₀ K : Fin n → Mode d) :
    coeff (A.antisymm d L n (C.planeBasis d L n K₀)) K = ((n.factorial : ℂ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * if K ∘ σ = K₀ then 1 else 0 := by
  have h0 : ∀ v : L2 d L n, coeff v K = innerSL ℂ (C.planeBasis d L n K) v :=
    fun v => (C.inner_planeBasis v K).symm
  have h1 : ∀ σ : Equiv.Perm (Fin n),
      innerSL ℂ (C.planeBasis d L n K) (A.permOp σ (C.planeBasis d L n K₀)) =
        if K ∘ σ = K₀ then 1 else 0 := fun σ => by
    rw [← h0]
    refine (C.coeff_compPerm σ (C.planeBasis d L n K₀) K).trans ?_
    rw [← C.inner_planeBasis, orthonormal_iff_ite.1 (C.planeBasis d L n).orthonormal]
  rw [h0, A.antisymm_apply, map_smul, map_sum, smul_eq_mul]
  simp only [map_smul, h1, smul_eq_mul]

/-- Disjoint occupied sets of modes, indexed by `m`. -/
@[expose] def slaterMode (d n : ℕ) (m : ℕ) : Fin n → Mode d := fun j _ => ((m * n + j : ℕ) : ℤ)

theorem slaterMode_eq (hd : 1 ≤ d) {m m' : ℕ} {j j' : Fin n}
    (h : slaterMode d n m j = slaterMode d n m' j') : m = m' ∧ j = j' := by
  have h1 : ((m * n + j : ℕ) : ℤ) = ((m' * n + j' : ℕ) : ℤ) := congrFun h ⟨0, hd⟩
  have h2 : m * n + j = m' * n + j' := by exact_mod_cast h1
  have hn : 0 < n := j.pos
  have h3 : m = m' := by
    have := congrArg (· / n) h2
    simpa [Nat.mul_add_div hn, mul_comm _ n, Nat.div_eq_of_lt] using this
  subst h3
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- Every Hilbert basis of a sector with `n ≥ 1` is infinite. -/
theorem infinite_of_hilbertBasis (hd : 1 ≤ d) (hn : 1 ≤ n) {κ : Type*}
    (b : HilbertBasis κ ℂ (sector d L n)) : Infinite κ := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let ψ : ℕ → sector d L n := fun m =>
    ⟨A.antisymm d L n (C.planeBasis d L n (slaterMode d n m)), A.antisymm_mem _⟩
  have h1 : ∀ m m', coeffCLM (slaterMode d n m') (ψ m) =
      if m = m' then ((n.factorial : ℂ)⁻¹) else 0 := by
    intro m m'
    rw [coeffCLM_apply]
    refine (coeff_antisymm_planeBasis _ _).trans ?_
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single 1]
      · simp
      · intro σ _ hσ
        rw [ite_eq_right, mul_zero]
        intro h2
        exact hσ (Equiv.ext fun j => (slaterMode_eq hd (congrFun h2 j)).2)
      · simp
    · rw [Finset.sum_eq_zero, mul_zero]
      intro σ _
      rw [ite_eq_right, mul_zero]
      intro h2
      exact h (slaterMode_eq hd (congrFun h2 ⟨0, hn⟩)).1.symm
  have h2 : LinearIndependent ℂ ψ := by
    rw [linearIndependent_iff']
    intro s g hg m hm
    have h3 := congrArg (coeffCLM (slaterMode d n m)) hg
    rw [map_sum, map_zero] at h3
    simp only [map_smul, h1, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', hm, ite_true] at h3
    exact (mul_eq_zero.1 h3).resolve_right
      (inv_ne_zero (Nat.cast_ne_zero.2 n.factorial_ne_zero))
  have h4 : (⊤ : Submodule ℂ (sector d L n)) = Submodule.span ℂ (Set.range b) := by
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    rw [← b.dense_span]
    exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
  have h5 : FiniteDimensional ℂ (sector d L n) := by
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    rw [← h4] at this
    exact Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℂ (sector d L n)) ≃ₗ[ℂ] _)
  have h6 := h2.finite
  exact not_finite ℕ

end NYMomentum.G

end
