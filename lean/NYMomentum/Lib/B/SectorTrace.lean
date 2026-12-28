module

public import NYMomentum.Lib.B.FourierNorm
public import NYMomentum.Defs.DensityMatrixM
public import NYMomentum.Defs.SectorProj
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace

/-!
# Sector projections and traces against `n_p`

A Hilbert basis of Fock space adapted to the sectors, the action of `sectorProj d L {m}`, and
`Tr(T n_p)` for positive trace class `T` as the nonnegative series `∑ᵢ ⟪a_p* bᵢ, T a_p* bᵢ⟫`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The projection onto the sector `m` keeps exactly the component `m`. -/
theorem sectorProj_singleton (m : ℕ) (Ψ : Fock d L) :
    sectorProj d L {m} Ψ = lp.single 2 m (Ψ m) := by
  have hmem (Φ : Fock d L) : Φ ∈ sectorSet d L {m} ↔ ∀ j, j ≠ m → Φ j = 0 := by
    simp only [sectorSet, Submodule.mem_iInf]
    rfl
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun Φ hΦ => ?_
  · rw [hmem]
    exact fun j hj => lp.single_apply_ne _ _ _ hj
  · rw [hmem] at hΦ
    have h : Φ = lp.single 2 m (Φ m) := by
      refine lp.ext (funext fun j => ?_)
      by_cases hj : j = m
      · subst hj; rw [lp.single_apply_self]
      · rw [hΦ j hj, lp.single_apply_ne _ _ _ hj]
    rw [h, ← inner_conj_symm, inner_single]
    have h0 : (Ψ - lp.single 2 m (Ψ m) : Fock d L) m = 0 := by
      change Ψ m - (lp.single 2 m (Ψ m) : Fock d L) m = 0
      rw [lp.single_apply_self, sub_self]
    rw [h0, inner_zero_right, map_zero]

/-- Quadratic form of the compression `Π_m T Π_m`. -/
theorem inner_compress (T : Fock d L →L[ℂ] Fock d L) (m : ℕ) (Ψ : Fock d L) :
    ⟪Ψ, (sectorProj d L {m} ∘L T ∘L sectorProj d L {m}) Ψ⟫_ℂ =
      ⟪Ψ m, T (lp.single 2 m (Ψ m)) m⟫_ℂ := by
  change ⟪Ψ, sectorProj d L {m} (T (sectorProj d L {m} Ψ))⟫_ℂ = _
  rw [sectorProj_singleton, sectorProj_singleton, ← inner_conj_symm, inner_single, inner_conj_symm]

/-- The compression of a positive operator to a sector is positive. -/
theorem compress_isPositive {T : Fock d L →L[ℂ] Fock d L} (hT : T.IsPositive) (m : ℕ) :
    (sectorProj d L {m} ∘L T ∘L sectorProj d L {m}).IsPositive := by
  have h := hT.adjoint_conj (sectorProj d L {m})
  have hs : (sectorProj d L {m}).adjoint = sectorProj d L {m} :=
    (isSelfAdjoint_starProjection (sectorSet d L {m})).adjoint_eq
  rwa [hs] at h

/-- A Hilbert basis of Fock space made of Hilbert bases of the sectors. -/
theorem exists_fockBasis (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    ∃ (ι : ℕ → Type) (c : ∀ m, ι m → sector d L m) (b : HilbertBasis (Σ m, ι m) ℂ (Fock d L)),
      ∀ i, b i = lp.single 2 i.1 (c i.1 i.2) := by
  choose w c hc using fun m : ℕ => exists_hilbertBasis ℂ (sector d L m)
  have ho : Orthonormal ℂ fun i : Σ m, w m => (lp.single 2 i.1 (c i.1 i.2) : Fock d L) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [lp.norm_single (by simp)]
      exact (c i.1).orthonormal.1 i.2
    · obtain ⟨m, i⟩ := i
      obtain ⟨m', j⟩ := j
      rw [inner_single]
      by_cases h : m = m'
      · subst h
        rw [lp.single_apply_self]
        refine (c m).orthonormal.2 fun h => hij ?_
        change i = j at h
        rw [h]
      · rw [lp.single_apply_ne _ _ _ h, inner_zero_right]
  have hb : (Submodule.span ℂ (Set.range fun i : Σ m, w m =>
      (lp.single 2 i.1 (c i.1 i.2) : Fock d L)))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun Ψ hΨ => lp.ext (funext fun m => ?_)
    rw [Submodule.mem_orthogonal] at hΨ
    refine (c m).repr.injective (lp.ext (funext fun i => ?_))
    have h := hΨ _ (Submodule.subset_span ⟨⟨m, i⟩, rfl⟩)
    rw [inner_single] at h
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
    exact h.trans (inner_zero_right _).symm
  refine ⟨fun m => w m, fun m => c m, HilbertBasis.mkOfOrthogonalEqBot ho hb, fun i => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- `Tr(T n_p) = ∑ᵢ ⟪a_p* bᵢ, T a_p* bᵢ⟫` for a positive trace class operator `T`. -/
theorem ofReal_trace_comp_occupation {T : Fock d L →L[ℂ] Fock d L} (hT : T.IsPositive)
    (ht : T.positiveTrace ≠ ∞) (k : Mode d) {ι : Type*} (b : HilbertBasis ι ℂ (Fock d L)) :
    ENNReal.ofReal (ContinuousLinearMap.trace (T ∘L occupation L k)).re =
      ∑' i, ENNReal.ofReal (⟪(annihilation (pw L k)).adjoint (b i),
        T ((annihilation (pw L k)).adjoint (b i))⟫_ℂ).re := by
  set A := annihilation (pw L k)
  have hTc := hT.mem_traceClass_iff_positiveTrace_ne_top.2 ht
  have h1 := TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule hTc A.adjoint
  have h2 := TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule A h1
  have hP : (A ∘L T ∘L A.adjoint).IsPositive := hT.conj_adjoint A
  have h3 : (T ∘L occupation L k).trace = (A ∘L T ∘L A.adjoint).trace :=
    (ContinuousLinearMap.trace_comp_comm A h1).symm
  rw [h3, hP.trace_eq_toReal_positiveTrace]
  have h4 : ((((A ∘L T ∘L A.adjoint).positiveTrace.toReal : ℝ) : ℂ)).re =
    (A ∘L T ∘L A.adjoint).positiveTrace.toReal := Complex.ofReal_re _
  refine (congrArg ENNReal.ofReal h4).trans ?_
  rw [ENNReal.ofReal_toReal (hP.mem_traceClass_iff_positiveTrace_ne_top.1 h2),
    hP.positiveTrace_eq_tsum b]
  refine tsum_congr fun i => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- The compression of a trace class operator has finite positive trace. -/
theorem compress_positiveTrace_ne_top {T : Fock d L →L[ℂ] Fock d L} (hT : T.IsPositive)
    (ht : T.positiveTrace ≠ ∞) (m : ℕ) :
    (sectorProj d L {m} ∘L T ∘L sectorProj d L {m}).positiveTrace ≠ ∞ := by
  rw [← (compress_isPositive hT m).mem_traceClass_iff_positiveTrace_ne_top]
  exact TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule _
    (TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule
      (hT.mem_traceClass_iff_positiveTrace_ne_top.2 ht) _)

/-- Creation maps the `m`-sector to the `(m+1)`-sector. -/
theorem creation_single (f : H1 d L) (m : ℕ) (φ : sector d L m) :
    (annihilation f).adjoint (lp.single 2 m φ : Fock d L) = lp.single 2 (m + 1) (creS m f φ) := by
  refine lp.ext (funext fun j => ?_)
  cases j with
  | zero => rw [creation_zero, lp.single_apply_ne _ _ _ (Nat.succ_ne_zero m).symm]
  | succ j =>
    rw [creation_succ]
    by_cases h : j = m
    · subst h; rw [lp.single_apply_self, lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ (by simpa using h), map_zero]

/-- `Tr(T n_p) = ∑_m Tr(Π_m T Π_m n_p)`; no commutation of `T` with the number operator is used. -/
theorem ofReal_trace_eq_tsum_sectors {T : Fock d L →L[ℂ] Fock d L} (hT : T.IsPositive)
    (ht : T.positiveTrace ≠ ∞) (k : Mode d) :
    ENNReal.ofReal (ContinuousLinearMap.trace (T ∘L occupation L k)).re =
      ∑' m : ℕ, ENNReal.ofReal (ContinuousLinearMap.trace
        ((sectorProj d L {m} ∘L T ∘L sectorProj d L {m}) ∘L occupation L k)).re := by
  obtain ⟨ι, c, b, hb⟩ := exists_fockBasis d L
  rw [ofReal_trace_comp_occupation hT ht k b, tsum_congr fun m =>
    ofReal_trace_comp_occupation (compress_isPositive hT m) (compress_positiveTrace_ne_top hT ht m)
      k b, _root_.tsum_comm]
  refine tsum_congr fun i => ?_
  rw [hb i, creation_single, tsum_eq_single (i.1 + 1)]
  · rw [inner_compress, lp.single_apply_self, inner_single]
  · intro m hm
    rw [inner_compress, lp.single_apply_ne _ _ _ hm, inner_zero_left]
    simp

end NYMomentum.B

end
