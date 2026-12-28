module

public import NYMomentum.Defs.FockGraph
public import NYMomentum.Support.SectorClosed
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Direct sums of self-adjoint operators on Fock space

The operator of `fockGraph A` acts sector by sector; it is self-adjoint if every `A n` is.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.A

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- `fockGraph` is the graph of its partial linear map. -/
theorem graph_fockGraph (A : ∀ n, sector d L n →ₗ.[ℂ] sector d L n) :
    (fockGraph A).toLinearPMap.graph = fockGraph A := by
  refine Submodule.toLinearPMap_graph_eq _ fun x hx h0 => ?_
  ext1
  funext n
  have h := hx n
  rw [h0] at h
  exact (A n).graph_fst_eq_zero_snd h rfl

/-- Membership in the graph of the direct sum. -/
theorem mem_graph_fock_iff (A : ∀ n, sector d L n →ₗ.[ℂ] sector d L n) (x y : Fock d L) :
    (x, y) ∈ (fockGraph A).toLinearPMap.graph ↔ ∀ n, (x n, y n) ∈ (A n).graph := by
  rw [graph_fockGraph]
  exact Iff.rfl

/-- Vectors concentrated in one sector lie in the graph of the direct sum. -/
theorem single_mem_graph_fock (A : ∀ n, sector d L n →ₗ.[ℂ] sector d L n) {n : ℕ}
    {x y : sector d L n} (h : (x, y) ∈ (A n).graph) :
    (lp.single 2 n x, lp.single 2 n y) ∈ (fockGraph A).toLinearPMap.graph := by
  rw [mem_graph_fock_iff]
  intro k
  rcases eq_or_ne k n with rfl | hk
  · simpa using h
  · rw [lp.single_apply_ne (E := fun n => sector d L n) 2 n x hk,
      lp.single_apply_ne (E := fun n => sector d L n) 2 n y hk]
    exact (A k).graph.zero_mem

/-- The direct sum of densely defined operators is densely defined. -/
theorem dense_domain_fock (A : ∀ n, sector d L n →ₗ.[ℂ] sector d L n)
    (hA : ∀ n, Dense ((A n).domain : Set (sector d L n))) :
    Dense ((fockGraph A).toLinearPMap.domain : Set (Fock d L)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  rw [Submodule.mem_orthogonal] at hy
  ext1
  funext n
  refine (hA n).eq_zero_of_inner_right (𝕜 := ℂ) fun x hx => ?_
  have h := hy _ (LinearPMap.mem_domain_of_mem_graph
    (single_mem_graph_fock A ((A n).mem_graph ⟨x, hx⟩)))
  rwa [lp.inner_single_left] at h

/-- **A direct sum of self-adjoint operators is self-adjoint.** -/
theorem isSelfAdjoint_fock (A : ∀ n, sector d L n →ₗ.[ℂ] sector d L n)
    (hA : ∀ n, IsSelfAdjoint (A n)) : IsSelfAdjoint (fockGraph A).toLinearPMap := by
  have hd := dense_domain_fock A fun n => (hA n).dense_domain
  rw [LinearPMap.isSelfAdjoint_def]
  refine LinearPMap.eq_of_eq_graph ?_
  ext ⟨x, y⟩
  rw [LinearPMap.mem_graph_adjoint_iff hd]
  constructor
  · intro h
    rw [mem_graph_fock_iff]
    intro n
    rw [(hA n).mem_graph_iff_forall_inner_eq]
    intro z
    obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff _).1
      (single_mem_graph_fock A ((A n).mem_graph z))
    have hw := h w
    simp only at hw1 hw2
    rw [hw1, hw2, lp.inner_single_right, lp.inner_single_right] at hw
    exact hw
  · intro h z
    rw [mem_graph_fock_iff] at h
    have hz := (mem_graph_fock_iff A _ _).1 ((fockGraph A).toLinearPMap.mem_graph z)
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n => ?_
    obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff _).1 (hz n)
    have hw := (hA n).mem_graph_iff_forall_inner_eq.1 (h n) w
    simp only at hw1 hw2
    rwa [hw1, hw2] at hw

end NYMomentum.A

end
