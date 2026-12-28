module

public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import NYMomentum.Defs.DensityMatrixM
public import NYMomentum.Defs.DensityMatrixProb
public import NYMomentum.Defs.ExpNormSq
public import NYMomentum.Lib.A.PropagatorSector
public import NYMomentum.Lib.B.Positivity

/-!
# Sector blocks of a density matrix (tex 640-655, 774-780)

The block of a density matrix in the `n`-particle sector is positive and compact. For an orthonormal
eigenbasis, each eigenvector with positive eigenvalue inherits the exponential moment of the state.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate ComplexOrder

public section

namespace NYMomentum.G

section Abstract

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator with finite trace is compact. -/
theorem isCompactOperator_of_positiveTrace {B : H →L[ℂ] H} (hB : B.IsPositive)
    (ht : B.positiveTrace ≠ ∞) : IsCompactOperator B :=
  ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top (hB.positiveTrace_eq_nuclearENorm ▸ ht)

/-- A positive compact operator has an orthonormal eigenbasis with nonnegative eigenvalues. -/
theorem exists_eigenbasis {B : H →L[ℂ] H} (hB : B.IsPositive) (hc : IsCompactOperator B) :
    ∃ (κ : Type u) (b : HilbertBasis κ ℂ H) (r : κ → ℝ), (∀ i, 0 ≤ r i) ∧
      ∀ i, B (b i) = (r i : ℂ) • b i := by
  obtain ⟨s, b, ν, hb, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hc hB.isSymmetric
  have h1 : ∀ i, B (b i) = ν i • b i := fun i => by
    rw [hb]; exact (hev i).apply_eq_smul
  have h2 : ∀ i, 0 ≤ ν i := fun i => by
    have h3 := hB.inner_nonneg_right (b i)
    rwa [h1, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i, RCLike.ofReal_one,
      one_pow, mul_one] at h3
  refine ⟨s, b, fun i => (ν i).re, fun i => (Complex.nonneg_iff.1 (h2 i)).1, fun i => ?_⟩
  have h4 : (((ν i).re : ℝ) : ℂ) = ν i :=
    Complex.ext rfl (by simpa using (Complex.nonneg_iff.1 (h2 i)).2)
  rw [h1, h4]

omit [CompleteSpace H] in
/-- Matrix elements in an eigenbasis. -/
theorem hasSum_inner_eigenbasis {B : H →L[ℂ] H} {κ : Type*} (b : HilbertBasis κ ℂ H) (r : κ → ℝ)
    (hb : ∀ i, B (b i) = (r i : ℂ) • b i) (x y : H) :
    HasSum (fun i => (r i : ℂ) * (⟪x, b i⟫_ℂ * ⟪b i, y⟫_ℂ)) ⟪x, B y⟫_ℂ := by
  have h1 := ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul B b (fun i => (r i : ℂ)) hb y
  refine ((innerSL ℂ x).hasSum h1).congr_fun fun j => ?_
  rw [innerSL_apply_apply, inner_smul_right, inner_smul_right, b.repr_apply_apply]
  ring

omit [CompleteSpace H] in
/-- A nonzero operator with an eigenbasis has a nonzero eigenvalue. -/
theorem exists_eigenvalue_ne_zero {B : H →L[ℂ] H} (hB0 : B ≠ 0) {κ : Type*}
    (b : HilbertBasis κ ℂ H) (r : κ → ℝ) (hb : ∀ i, B (b i) = (r i : ℂ) • b i) :
    ∃ i, r i ≠ 0 := by
  by_contra! hc
  refine hB0 (ContinuousLinearMap.ext fun x => ?_)
  refine (ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul B b
    (fun i => (r i : ℂ)) hb x).unique ?_
  simp only [hc, Complex.ofReal_zero, zero_smul]
  exact hasSum_zero

end Abstract

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The block of an operator on Fock space in the `n`-particle sector. -/
@[expose] noncomputable def block (n : ℕ) (T : Fock d L →L[ℂ] Fock d L) :
    sector d L n →L[ℂ] sector d L n :=
  (A.sectorIncl d L n).toContinuousLinearMap.adjoint ∘L T ∘L
    (A.sectorIncl d L n).toContinuousLinearMap

theorem inner_block (T : Fock d L →L[ℂ] Fock d L) (x y : sector d L n) :
    ⟪x, block n T y⟫_ℂ = ⟪x, T (lp.single 2 n y) n⟫_ℂ := by
  rw [block, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ← A.inner_sectorIncl]
  rfl

theorem block_apply (T : Fock d L →L[ℂ] Fock d L) (y : sector d L n) :
    block n T y = T (lp.single 2 n y) n :=
  ext_inner_left ℂ fun x => inner_block T x y

theorem isPositive_block {T : Fock d L →L[ℂ] Fock d L} (hT : T.IsPositive) :
    (block n T).IsPositive := hT.adjoint_conj _

theorem isCompactOperator_block {T : Fock d L →L[ℂ] Fock d L} (hT : T.IsPositive)
    (ht : T.positiveTrace ≠ ∞) : IsCompactOperator (block n T) :=
  ((isCompactOperator_of_positiveTrace hT ht).comp_clm
    (A.sectorIncl d L n).toContinuousLinearMap).clm_comp _

/-- **Moment bound for eigenvectors** (tex 650-655, 780-783). `U` is a unitary with adjoint `V`; the block of
the state is `U B V`, and `b` is an eigenbasis of `B`. -/
theorem moment_le (Γ : DensityMatrix d L) (a : ℝ) {B U V : sector d L n →L[ℂ] sector d L n}
    (hUV : ∀ x y, ⟪V x, y⟫_ℂ = ⟪x, U y⟫_ℂ)
    (hΓ : ∀ φ χ : sector d L n, ⟪φ, Γ.op (lp.single 2 n χ) n⟫_ℂ = ⟪V φ, B (V χ)⟫_ℂ)
    {κ : Type*} (b : HilbertBasis κ ℂ (sector d L n)) (r : κ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hb : ∀ i, B (b i) = (r i : ℂ) • b i) (i : κ) :
    ENNReal.ofReal (r i) * expNormSq a (U (b i) : L2 d L n) ≤ ENNReal.ofReal (L ^ d) * Γ.M a := by
  refine le_trans ?_ (NYMomentum.B.tsum_expNormSq_le Γ a r (fun i => U (b i)) hr fun φ χ => ?_)
  · exact le_tsum (fun i => ENNReal.ofReal (r i) * expNormSq a (U (b i) : L2 d L n)) i
  · rw [hΓ]
    refine (hasSum_inner_eigenbasis b r hb (V φ) (V χ)).congr_fun fun j => ?_
    rw [hUV φ, ← inner_conj_symm (b j), hUV χ, inner_conj_symm]

/-- If a state has a positive probability of a particle number in `S`, then some block with
particle number in `S` is nonzero. -/
theorem exists_block_ne_zero (Γ : DensityMatrix d L) {S : Set ℕ} (h : 0 < Γ.prob S) :
    ∃ n ∈ S, block n Γ.op ≠ 0 := by
  by_contra! hc
  have h1 : ∀ n ∈ S, ∀ x : sector d L n, Γ.op (lp.single 2 n x) = 0 := by
    intro n hn x
    obtain ⟨Q, hQ⟩ := ContinuousLinearMap.isPositive_iff_exists_eq_adjoint_comp_self.1 Γ.pos
    have h2 : ⟪x, block n Γ.op x⟫_ℂ = 0 := by rw [hc n hn]; simp
    rw [inner_block, ← A.inner_sectorIncl, A.sectorIncl_apply, hQ,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_zero] at h2
    rw [hQ, ContinuousLinearMap.comp_apply, h2, map_zero]
  have h3 : Γ.op ∘L sectorProj d L S = 0 := by
    ext1 Ψ
    have h4 := Γ.op.hasSum (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top (sectorProj d L S Ψ))
    refine h4.unique ?_
    convert hasSum_zero with n
    by_cases hn : n ∈ S
    · exact h1 n hn _
    · rw [A.sectorProj_apply_of_notMem hn, lp.single_zero, map_zero]
  rw [DensityMatrix.prob, h3] at h
  simp at h

end NYMomentum.G

end
