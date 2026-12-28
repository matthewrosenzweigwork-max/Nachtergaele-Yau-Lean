module

public import NYMomentum.Lib.C.Compact
public import NYMomentum.Lib.Shared.GaussianLattice

/-!
# Gaussian sums over momentum configurations, and nontriviality of the sectors
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The Gaussian is summable over the momentum configurations of `n` particles. -/
theorem summable_exp_sqMom {a : ℝ} (ha : 0 < a) :
    Summable fun K : Fin n → Mode d => Real.exp (-(a * sqMom L K)) := by
  have hL : (0 : ℝ) < L := Fact.out
  set c : ℝ := a * (2 * Real.pi / L) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have h := (Shared.summable_pi_prod_and_tsum_le (d := n * d) (fun k => (Real.exp_pos _).le)
    (Shared.summable_int_gaussian_and_tsum_le hc0).1).1
  let e : (Fin n → Mode d) ≃ (Fin (n * d) → ℤ) :=
    (Equiv.curry (Fin n) (Fin d) ℤ).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl ℤ))
  refine (e.summable_iff.2 h).congr fun K => ?_
  have h1 (k : Fin n × Fin d) : e K (finProdFinEquiv k) = K k.1 k.2 := by
    simp [e, Equiv.arrowCongr, Function.uncurry]
  rw [Function.comp_apply, ← Equiv.prod_comp finProdFinEquiv, ← Real.exp_sum]
  simp only [h1]
  rw [Fintype.sum_prod_type, sqMom, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change -c * (K j i : ℝ) ^ 2 = -(a * (2 * Real.pi / L * (K j i : ℝ)) ^ 2)
  rw [hc]; ring

/-- For `d ≥ 1` every sector is nonzero. -/
theorem exists_sector_ne_zero (hd : 1 ≤ d) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    ∃ ψ : sector d L n, ψ ≠ 0 := by
  classical
  let K₀ : Fin n → Mode d := fun j _ => (j : ℤ)
  have hK₀ : Function.Injective K₀ := fun i j h => by
    have h1 : (i : ℤ) = (j : ℤ) := congrFun h ⟨0, hd⟩
    exact Fin.ext (by exact_mod_cast h1)
  let c (K : Fin n → Mode d) : ℂ :=
    ∑ σ : Equiv.Perm (Fin n), if K = K₀ ∘ σ then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0
  have hc : Summable fun K => ‖c K‖ ^ 2 := by
    refine summable_of_ne_finset_zero (s := (orbit_invariant K₀).1.toFinset) fun K hK => ?_
    have : c K = 0 := Finset.sum_eq_zero fun σ _ => ite_eq_right fun h =>
      hK ((orbit_invariant K₀).1.mem_toFinset.2 ⟨σ, h.symm⟩)
    rw [this]; simp
  obtain ⟨f, hf⟩ := exists_coeff_eq (L := L) hc
  have hanti (τ : Equiv.Perm (Fin n)) (K : Fin n → Mode d) :
      c (K ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * c K := by
    simp only [c]
    rw [← Equiv.sum_comp (Equiv.mulRight τ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : (K ∘ τ = K₀ ∘ (Equiv.mulRight τ σ : Equiv.Perm (Fin n))) ↔ K = K₀ ∘ σ := by
      refine ⟨fun h => funext fun j => ?_, fun h => by rw [h]; rfl⟩
      have := congrFun h (τ.symm j)
      simpa using this
    simp only [h1]
    split_ifs
    · rw [Equiv.coe_mulRight, Equiv.Perm.sign_mul]; push_cast; ring
    · simp
  refine ⟨⟨f, (mem_sector_iff_coeff f).2 fun τ K => by rw [hf, hf, hanti]⟩, fun h => ?_⟩
  have h0 : f = 0 := congrArg Subtype.val h
  have h1 : c K₀ = 1 := by
    simp only [c]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro σ _ hσ
      refine ite_eq_right fun h => hσ ?_
      ext j
      exact congrArg Fin.val (hK₀ (congrFun h j)).symm
    · simp
  rw [← hf, h0, coeff_zero] at h1
  exact zero_ne_one h1

end NYMomentum.C

end
