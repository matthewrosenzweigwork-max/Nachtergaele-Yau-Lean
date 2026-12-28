module

public import NYMomentum.Defs.Propagator
public import NYMomentum.Defs.SectorPropagator
public import NYMomentum.Defs.SectorProj
public import NYMomentum.Lib.A.FockOperator
public import NYMomentum.Lib.A.Restriction

/-!
# The propagator acts sector by sector
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.A

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- The inclusion of the `n`-particle sector into Fock space. -/
def sectorIncl (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) : sector d L n →ₗᵢ[ℂ] Fock d L where
  toLinearMap := lp.lsingle (E := fun n : ℕ => sector d L n) 2 n
  norm_map' x := lp.norm_single (E := fun n : ℕ => sector d L n) (by norm_num) n x

/-- `sectorIncl` is `lp.single`. -/
theorem sectorIncl_apply (n : ℕ) (x : sector d L n) :
    sectorIncl d L n x = lp.single (E := fun n : ℕ => sector d L n) 2 n x := rfl

/-- Inner products with a one-sector vector. -/
theorem inner_sectorIncl (n : ℕ) (x : sector d L n) (Ψ : Fock d L) :
    ⟪sectorIncl d L n x, Ψ⟫_ℂ = ⟪x, Ψ n⟫_ℂ := by
  rw [sectorIncl_apply, lp.inner_single_left]

/-- The inclusion intertwines a summand with the direct sum. -/
theorem intertwines_sectorIncl (A : ∀ n, sector d L n →ₗ.[ℂ] sector d L n) (n : ℕ) :
    (A n).Intertwines (fockGraph A).toLinearPMap (sectorIncl d L n).toContinuousLinearMap := by
  rw [LinearPMap.intertwines_iff_forall_mem_graph]
  exact fun p hp => single_mem_graph_fock A hp

/-- **Bounded Borel functions of a direct sum act sector by sector.** -/
theorem integral_spectralPVM_fock_apply (A : ∀ n, sector d L n →ₗ.[ℂ] sector d L n)
    (hA : ∀ n, IsSelfAdjoint (A n)) (hF : IsSelfAdjoint (fockGraph A).toLinearPMap)
    (f : TauCeti.BoundedBorelFunction ℝ) (Ψ : Fock d L) (n : ℕ) :
    ((fockGraph A).toLinearPMap.spectralPVM hF).integral f Ψ n =
      ((A n).spectralPVM (hA n)).integral f (Ψ n) := by
  refine ext_inner_left ℂ fun x => ?_
  rw [← inner_sectorIncl, ← TauCeti.ProjValMeasure.inner_integral_star_left,
    integral_spectralPVM_isometry hF (hA n) (sectorIncl d L n) (intertwines_sectorIncl A n),
    inner_sectorIncl, TauCeti.ProjValMeasure.inner_integral_star_left]

/-- `e^{-itH}` acts sector by sector. -/
theorem propagator_apply (W : Interaction d R) (t : ℝ) (Ψ : Fock d L) (n : ℕ) :
    propagator W t Ψ n = sectorPropagator W n t (Ψ n) :=
  integral_spectralPVM_fock_apply (hamiltonianN W L) (isSelfAdjoint_hamiltonianN W)
    (isSelfAdjoint_hamiltonian W) _ Ψ n

/-- Membership in the span of the sectors with particle number in `S`. -/
theorem mem_sectorSet_iff (S : Set ℕ) (Ψ : Fock d L) :
    Ψ ∈ sectorSet d L S ↔ ∀ n ∉ S, Ψ n = 0 := by
  simp only [sectorSet, Submodule.mem_iInf]
  exact Iff.rfl

/-- `1_{𝒩 ∈ S}` keeps the sectors in `S`. -/
theorem sectorProj_apply_of_mem {S : Set ℕ} {n : ℕ} (hn : n ∈ S) (Ψ : Fock d L) :
    sectorProj d L S Ψ n = Ψ n := by
  refine ext_inner_left ℂ fun x => ?_
  have hx : sectorIncl d L n x ∈ sectorSet d L S := by
    rw [mem_sectorSet_iff]
    intro k hk
    exact lp.single_apply_ne (E := fun n : ℕ => sector d L n) 2 n x fun h => hk (h ▸ hn)
  rw [← inner_sectorIncl, ← inner_sectorIncl, sectorProj,
    ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hx]

/-- `1_{𝒩 ∈ S}` removes the sectors outside `S`. -/
theorem sectorProj_apply_of_notMem {S : Set ℕ} {n : ℕ} (hn : n ∉ S) (Ψ : Fock d L) :
    sectorProj d L S Ψ n = 0 :=
  (mem_sectorSet_iff S _).1 (Submodule.starProjection_apply_mem _ Ψ) n hn

/-- The propagator commutes with the particle-number projections. -/
theorem propagator_sectorProj (W : Interaction d R) (t : ℝ) (S : Set ℕ) :
    propagator (L := L) W t ∘L sectorProj d L S = sectorProj d L S ∘L propagator W t := by
  refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => ?_)
  change propagator W t (sectorProj d L S Ψ) n = sectorProj d L S (propagator W t Ψ) n
  by_cases hn : n ∈ S
  · rw [propagator_apply, sectorProj_apply_of_mem hn, sectorProj_apply_of_mem hn, propagator_apply]
  · rw [propagator_apply, sectorProj_apply_of_notMem hn, sectorProj_apply_of_notMem hn, map_zero]

end NYMomentum.A

end
