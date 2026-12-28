module

public import NYMomentum.Lib.I.FreeGas
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixM
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Lib.A.Evolution
public import NYMomentum.Support.GraphHamiltonianN

/-!
# The free evolution does not change the occupation numbers
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

theorem mem_graph_hamiltonianN_free (u v : sector d L n) :
    (u, v) ∈ (hamiltonianN (freeInteraction d) L n).graph ↔
      ∀ K, coeff (v : L2 d L n) K =
        ((∑ j, ‖momentum L (K j)‖ ^ 2 / 2 : ℝ) : ℂ) * coeff (u : L2 d L n) K := by
  rw [graph_hamiltonianN]
  refine forall_congr' fun K => ?_
  have h1 (X : Config d L n) : pairPotential (freeInteraction d) X = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => periodic_free _
  simp only [h1, mul_zero, Complex.ofReal_zero, zero_mul, integral_zero, add_zero]

/-- The occupation numbers commute with the free Hamiltonian. -/
theorem intertwines_occupation (k : Mode d) :
    (hamiltonian (freeInteraction d) L).Intertwines (hamiltonian (freeInteraction d) L)
      (occupation L k) := by
  rw [LinearPMap.intertwines_iff_forall_mem_graph]
  rintro ⟨x, y⟩ hp
  refine (A.mem_graph_fock_iff _ _ _).2 fun n => ?_
  have h := (mem_graph_hamiltonianN_free _ _).1 ((A.mem_graph_fock_iff _ _ _).1 hp n)
  refine (mem_graph_hamiltonianN_free _ _).2 fun K => ?_
  change coeff (occupation L k y n : L2 d L n) K = _ * coeff (occupation L k x n : L2 d L n) K
  rw [coeff_occupation, coeff_occupation, h K]
  ring

theorem propagator_comp_occupation (t : ℝ) (k : Mode d) :
    propagator (L := L) (freeInteraction d) t ∘L occupation L k =
      occupation L k ∘L propagator (freeInteraction d) t := by
  have h := (isSelfAdjoint_hamiltonian (L := L) (freeInteraction d)).intertwines_iff_forall_commute_spectralPVM_proj
    (occupation L k)
  exact ((((hamiltonian (freeInteraction d) L).spectralPVM
    (isSelfAdjoint_hamiltonian (freeInteraction d))).forall_commute_integral_iff
      (occupation L k)).2 (fun B hB => (h.1 (intertwines_occupation k) B hB).symm)
        (TauCeti.BoundedBorelFunction.expSymbol (-t))).eq.symm

/-- **The free evolution conserves every occupation number.** -/
theorem N_evolve_free (Γ : DensityMatrix d L) (t : ℝ) (k : Mode d) :
    (Γ.evolve (freeInteraction d) t).N k = Γ.N k := by
  set U := propagator (L := L) (freeInteraction d) t with hU
  set V := propagator (L := L) (freeInteraction d) (-t) with hV
  have hVU : V ∘L U = ContinuousLinearMap.id ℂ _ := A.propagator_neg_comp _ t
  change (ContinuousLinearMap.trace ((U ∘L Γ.op ∘L V) ∘L occupation L k)).re =
    (ContinuousLinearMap.trace (Γ.op ∘L occupation L k)).re
  have h1 : (U ∘L Γ.op ∘L V) ∘L occupation L k = U ∘L ((Γ.op ∘L occupation L k) ∘L V) := by
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, propagator_comp_occupation]
  have h2 := TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule
    (op_comp_mem Γ (occupation L k)) V
  rw [h1, ContinuousLinearMap.trace_comp_comm U h2, ContinuousLinearMap.comp_assoc, hVU,
    ContinuousLinearMap.comp_id]

theorem momentumMeasure_evolve_free (Γ : DensityMatrix d L) (t : ℝ) :
    (Γ.evolve (freeInteraction d) t).momentumMeasure = Γ.momentumMeasure := by
  unfold DensityMatrix.momentumMeasure
  simp only [N_evolve_free]

theorem M_evolve_free (Γ : DensityMatrix d L) (t a : ℝ) :
    (Γ.evolve (freeInteraction d) t).M a = Γ.M a := by
  unfold DensityMatrix.M
  simp only [N_evolve_free]

end NYMomentum.I

end
