module

public import NYMomentum.Defs.EnergyGraph
public import NYMomentum.Lib.A.SectorPerm
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Diagonal
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing

/-!
# Self-adjointness of the operator of `energyGraph`

On all of `L²(Λⁿ)` the operator is a real diagonal operator in the plane-wave basis plus the bounded
self-adjoint multiplication by `s · V_n`. For a PERMUTATION-INVARIANT symbol `m` it commutes with
all particle permutations, so the antisymmetric sector reduces it and the reduced part, which is the
operator of `energyGraph W L n m s`, is self-adjoint.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.A

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- `energyGraph` is the graph of its partial linear map. -/
theorem graph_energyGraph (W : Interaction d R) (m : (Fin n → Mode d) → ℝ) (s : ℝ) :
    (energyGraph W L n m s).toLinearPMap.graph = energyGraph W L n m s := by
  refine Submodule.toLinearPMap_graph_eq _ fun x hx h0 => ?_
  have h : EnergyRel W m s (x.1 : L2 d L n) (x.2 : L2 d L n) := hx
  rw [h0] at h
  exact Subtype.ext h.eq_zero

/-- The operator `m(P) + s · V_n` on all of `L²(Λⁿ)`, without antisymmetry. -/
def fullEnergy (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (n : ℕ)
    (m : (Fin n → Mode d) → ℝ) (s : ℝ) : L2 d L n →ₗ.[ℂ] L2 d L n :=
  (mulPot W s : L2 d L n →L[ℂ] L2 d L n).toLinearMap +ᵥ
    (planeBasis d L n).diagonalPMap fun K => (m K : ℂ)

/-- The graph of `fullEnergy` is the relation defining `energyGraph`. -/
theorem mem_graph_fullEnergy (W : Interaction d R) (m : (Fin n → Mode d) → ℝ) (s : ℝ)
    (ψ φ : L2 d L n) : (ψ, φ) ∈ (fullEnergy W L n m s).graph ↔ EnergyRel W m s ψ φ := by
  have h1 : (ψ, φ) ∈ (fullEnergy W L n m s).graph ↔
      (ψ, φ - mulPot W s ψ) ∈ ((planeBasis d L n).diagonalPMap fun K => (m K : ℂ)).graph := by
    rw [LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    change (x : L2 d L n) = ψ at hx
    subst hx
    rw [eq_sub_iff_add_eq, add_comm]
    exact Iff.rfl
  rw [h1, HilbertBasis.mem_graph_diagonalPMap_iff, energyRel_iff]
  refine forall_congr' fun K => ?_
  rw [coeff_eq_inner, coeff_eq_inner, coeff_eq_inner, inner_sub_right, sub_eq_iff_eq_add]

/-- `fullEnergy` is self-adjoint, for every real symbol. -/
theorem isSelfAdjoint_fullEnergy (W : Interaction d R) (m : (Fin n → Mode d) → ℝ) (s : ℝ) :
    IsSelfAdjoint (fullEnergy W L n m s) := by
  refine LinearPMap.isSelfAdjoint_perturb_bounded
    ((planeBasis d L n).isSelfAdjoint_diagonalPMap ?_) (isSelfAdjoint_mulPot W s)
  ext K
  simp

/-- Permutations preserve the energy relation if the symbol is permutation invariant. -/
theorem EnergyRel.permOp {W : Interaction d R} {m : (Fin n → Mode d) → ℝ} {s : ℝ}
    (hm : ∀ (σ : Equiv.Perm (Fin n)) K, m (K ∘ σ) = m K) (σ : Equiv.Perm (Fin n))
    {ψ φ : L2 d L n} (h : EnergyRel W m s ψ φ) :
    EnergyRel W m s (A.permOp σ ψ) (A.permOp σ φ) := by
  have key : ∀ (χ : L2 d L n) K, coeff (A.permOp σ χ) K = coeff χ (K ∘ σ) := fun χ K => by
    have hb := permOp_planeBasis (L := L) σ (K ∘ σ)
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at hb
    rw [coeff_eq_inner, coeff_eq_inner, ← hb, inner_permOp]
  rw [energyRel_iff] at *
  intro K
  rw [mulPot_permOp, key, key, key, h, hm]

/-- The antisymmetric sector reduces `fullEnergy` if the symbol is permutation invariant. -/
theorem isReducing_sector (W : Interaction d R) {m : (Fin n → Mode d) → ℝ}
    (hm : ∀ (σ : Equiv.Perm (Fin n)) K, m (K ∘ σ) = m K) (s : ℝ) :
    (fullEnergy W L n m s).IsReducing (sector d L n) := by
  rw [LinearPMap.isReducing_iff_starProjection_mem_graph]
  intro ψ φ h
  rw [mem_graph_fullEnergy] at h
  have h1 : ∀ σ : Equiv.Perm (Fin n), (permOp σ ψ, permOp σ φ) ∈ (fullEnergy W L n m s).graph :=
    fun σ => (mem_graph_fullEnergy W m s _ _).2 (h.permOp hm σ)
  have h2 := (fullEnergy W L n m s).graph.smul_mem ((n.factorial : ℂ)⁻¹)
    ((fullEnergy W L n m s).graph.sum_mem fun σ (_ : σ ∈ Finset.univ) =>
      (fullEnergy W L n m s).graph.smul_mem ((Equiv.Perm.sign σ : ℤ) : ℂ) (h1 σ))
  rw [starProjection_sector, starProjection_sector, antisymm_apply, antisymm_apply]
  convert h2 using 1
  simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

/-- **Self-adjointness for a permutation-invariant symbol.** Without `hm` the statement is false:
the sector is then in general not invariant. -/
theorem isSelfAdjoint_energyGraph (W : Interaction d R) {m : (Fin n → Mode d) → ℝ}
    (hm : ∀ (σ : Equiv.Perm (Fin n)) K, m (K ∘ σ) = m K) (s : ℝ) :
    IsSelfAdjoint (energyGraph W L n m s).toLinearPMap := by
  have hR := isReducing_sector (L := L) W hm s
  have h := hR.isSelfAdjoint_restrict (isSelfAdjoint_fullEnergy W m s)
  have he : (energyGraph W L n m s).toLinearPMap =
      (fullEnergy W L n m s).restrict hR.isInvariant.apply_mem := by
    refine LinearPMap.eq_of_eq_graph ?_
    rw [graph_energyGraph, LinearPMap.graph_restrict]
    ext ⟨ψ, φ⟩
    exact (mem_graph_fullEnergy W m s (ψ : L2 d L n) (φ : L2 d L n)).symm
  rw [he]
  exact h

end NYMomentum.A

end
