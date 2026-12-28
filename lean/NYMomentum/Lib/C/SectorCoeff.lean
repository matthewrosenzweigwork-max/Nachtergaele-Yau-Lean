module

public import NYMomentum.Defs.Sector
public import NYMomentum.Lib.C.Momentum
public import NYMomentum.Support.SectorClosed

/-!
# The antisymmetric sector in Fourier space

`ψ` is antisymmetric if and only if its Fourier coefficients are antisymmetric in the momenta.
Truncating the coefficients to a finite permutation-invariant set keeps `ψ` in the sector, and the
truncated function has a momentum. Hence the vectors with a momentum are dense in the sector.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

omit [Fact (0 < L)] in
/-- Permuting the positions permutes the momenta. -/
theorem planeWave_comp (σ : Equiv.Perm (Fin n)) (K : Fin n → Mode d) (X : Config d L n) :
    planeWave L (K ∘ σ) (X ∘ σ) = planeWave L K X := by
  simp only [planeWave, Function.comp_apply]
  rw [Equiv.prod_comp σ fun j => ∏ i, AddCircle.fourier (K j i) (X j i)]

/-- Fourier coefficients of a function composed with a permutation of the particles. -/
theorem coeff_compPerm (σ : Equiv.Perm (Fin n)) (ψ : L2 d L n) (K : Fin n → Mode d) :
    coeff (Lp.compMeasurePreserving _ (measurePreserving_perm (d := d) (L := L) σ) ψ) K =
      coeff ψ (K ∘ σ) := by
  have hm := measurePreserving_perm (d := d) (L := L) σ
  have hF : AEStronglyMeasurable (fun Y : Config d L n => conj (planeWave L (K ∘ σ) Y) * ψ Y)
      volume := by
    refine AEStronglyMeasurable.mul ?_ (Lp.aestronglyMeasurable ψ)
    refine Continuous.aestronglyMeasurable (Complex.continuous_conj.comp ?_)
    unfold planeWave; fun_prop
  have h1 : coeff ψ (K ∘ σ) = ∫ X : Config d L n, conj (planeWave L (K ∘ σ) (X ∘ σ)) * ψ (X ∘ σ) := by
    rw [coeff]
    nth_rw 1 [← hm.map_eq]
    exact integral_map hm.aemeasurable (by rw [hm.map_eq]; exact hF)
  rw [h1, coeff]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving ψ hm] with X hX
  rw [hX, planeWave_comp]; rfl

/-- Antisymmetry in position space is antisymmetry in momentum space. -/
theorem mem_sector_iff_coeff (ψ : L2 d L n) : ψ ∈ sector d L n ↔
    ∀ (σ : Equiv.Perm (Fin n)) (K : Fin n → Mode d),
      coeff ψ (K ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * coeff ψ K := by
  rw [sector, Submodule.mem_iInf]
  refine forall_congr' fun σ => ?_
  rw [LinearMap.mem_ker]
  have h : (((Lp.compMeasurePreservingₗᵢ ℂ _
      (measurePreserving_perm (d := d) (L := L) σ)).toContinuousLinearMap
      - ((Equiv.Perm.sign σ : ℤ) : ℂ) • ContinuousLinearMap.id ℂ (L2 d L n)).toLinearMap) ψ =
      Lp.compMeasurePreserving _ (measurePreserving_perm (d := d) (L := L) σ) ψ -
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • ψ := rfl
  rw [h, sub_eq_zero]
  constructor
  · intro h K
    rw [← coeff_compPerm, h, coeff_smul]
  · intro h
    refine ext_coeff fun K => ?_
    rw [coeff_compPerm, coeff_smul, h K]

/-- Truncation of the Fourier coefficients to a finite permutation-invariant set. -/
theorem exists_truncation (g : L2 d L n) (hg : g ∈ sector d L n) {S : Set (Fin n → Mode d)}
    (hS : S.Finite) (hinv : ∀ (σ : Equiv.Perm (Fin n)) (K), K ∘ σ ∈ S ↔ K ∈ S) :
    ∃ f ∈ sector d L n, (∃ D, IsMomentum f D) ∧ (∀ K ∈ S, coeff f K = coeff g K) ∧
      ∀ K ∉ S, coeff f K = 0 := by
  classical
  have hsum (c : (Fin n → Mode d) → ℂ) : Summable fun K => ‖if K ∈ S then c K else 0‖ ^ 2 := by
    refine summable_of_ne_finset_zero (s := hS.toFinset) fun K hK => ?_
    rw [Set.Finite.mem_toFinset] at hK
    simp [hK]
  obtain ⟨f, hf⟩ := exists_coeff_eq (L := L) (hsum (coeff g))
  choose D hD using fun (j : Fin n) (i : Fin d) =>
    exists_coeff_eq (L := L) (hsum fun K => ((momentum L (K j)).ofLp i : ℂ) * coeff g K)
  refine ⟨f, ?_, ⟨D, fun j i K => ?_⟩, fun K hK => by rw [hf, ite_eq_left hK],
    fun K hK => by rw [hf, ite_eq_right hK]⟩
  · rw [mem_sector_iff_coeff] at hg ⊢
    intro σ K
    simp only [hf, hinv, hg, mul_ite, mul_zero]
  · rw [hD, hf, mul_ite, mul_zero]

/-- The orbit of a momentum configuration under permutations is finite and invariant. -/
theorem orbit_invariant (K₀ : Fin n → Mode d) :
    (Set.range fun σ : Equiv.Perm (Fin n) => K₀ ∘ σ).Finite ∧
      ∀ (σ : Equiv.Perm (Fin n)) (K), K ∘ σ ∈ (Set.range fun σ : Equiv.Perm (Fin n) => K₀ ∘ σ) ↔
        K ∈ (Set.range fun σ : Equiv.Perm (Fin n) => K₀ ∘ σ) := by
  refine ⟨Set.finite_range _, fun σ K => ⟨?_, ?_⟩⟩
  · rintro ⟨τ, h⟩
    refine ⟨σ⁻¹.trans τ, funext fun j => ?_⟩
    have := congrFun h (σ⁻¹ j)
    simpa using this
  · rintro ⟨τ, rfl⟩
    exact ⟨σ.trans τ, rfl⟩

/-- A vector of the sector orthogonal to all vectors with a momentum vanishes. -/
theorem eq_zero_of_orthogonal {g : L2 d L n} (hg : g ∈ sector d L n)
    (h : ∀ f ∈ sector d L n, (∃ D, IsMomentum f D) → ⟪f, g⟫_ℂ = 0) : g = 0 := by
  refine ext_coeff fun K₀ => ?_
  obtain ⟨hS, hinv⟩ := orbit_invariant K₀
  obtain ⟨f, hf, hD, h1, h2⟩ := exists_truncation g hg hS hinv
  have h3 : ⟪f, f⟫_ℂ = ⟪f, g⟫_ℂ := by
    rw [← (planeBasis d L n).tsum_inner_mul_inner f f, ← (planeBasis d L n).tsum_inner_mul_inner f g]
    refine tsum_congr fun K => ?_
    by_cases hK : K ∈ Set.range fun σ : Equiv.Perm (Fin n) => K₀ ∘ σ
    · rw [inner_planeBasis, inner_planeBasis, h1 K hK]
    · rw [← inner_conj_symm, inner_planeBasis, h2 K hK]; simp
  rw [h f hf hD, inner_self_eq_zero] at h3
  rw [← h1 K₀ ⟨1, rfl⟩, h3]

end NYMomentum.C

end
