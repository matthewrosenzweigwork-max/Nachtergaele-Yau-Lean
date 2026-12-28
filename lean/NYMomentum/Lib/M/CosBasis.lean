module

public import NYMomentum.Lib.C.Compact
public import NYMomentum.Lib.M.CosPotential
public import NYMomentum.Lib.M.PerturbedBasis

/-!
# Eigenbasis on the odd functions of the relative coordinate (2703-2708)

The restriction of `-½Δ₁ - ½Δ₂ + v cos(2π(x₁-x₂)/L)` to the odd functions of the relative coordinate has
compact resolvent, hence an orthonormal basis of eigenfunctions with energies tending to infinity.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {L : ℝ} [Fact (0 < L)]

/-- The inclusion of the odd functions of the relative coordinate. -/
@[expose] noncomputable def oddL (L : ℝ) [Fact (0 < L)] : relOdd L →L[ℂ] L2 1 L 2 :=
  (sector 1 L 2).subtypeL ∘L (relOdd L).subtypeL

theorem inner_oddL (x y : relOdd L) : ⟪oddL L x, oddL L y⟫_ℂ = ⟪x, y⟫_ℂ := rfl

theorem norm_oddL (x : relOdd L) : ‖oddL L x‖ = ‖x‖ := rfl

theorem oddL_injective : Function.Injective (oddL L) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem oddL_mem (x : relOdd L) : oddL L x ∈ sector 1 L 2 := (x : sector 1 L 2).2

theorem coeff_oddL (x : relOdd L) {K : Fin 2 → Mode 1} (hK : K 0 + K 1 ≠ 0) :
    coeff (oddL L x) K = 0 := x.2 K hK

theorem isClosed_relOdd : IsClosed (relOdd L : Set (sector 1 L 2)) := by
  have h : (relOdd L : Set (sector 1 L 2)) =
      ⋂ K : Fin 2 → Mode 1, ⋂ _ : K 0 + K 1 ≠ 0, {ψ : sector 1 L 2 | coeff (ψ : L2 1 L 2) K = 0} := by
    ext ψ
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [h]
  exact isClosed_iInter fun K => isClosed_iInter fun _ =>
    isClosed_eq ((C.continuous_coeff K).comp continuous_subtypeVal) continuous_const

instance : CompleteSpace (relOdd L) := isClosed_relOdd.completeSpace_coe

/-- Restriction of an operator that preserves the odd functions. -/
theorem exists_restrict (T : L2 1 L 2 →L[ℂ] L2 1 L 2) (h1 : ∀ x : relOdd L, T (oddL L x) ∈ sector 1 L 2)
    (h2 : ∀ (x : relOdd L) (K : Fin 2 → Mode 1), K 0 + K 1 ≠ 0 → coeff (T (oddL L x)) K = 0) :
    ∃ T' : relOdd L →L[ℂ] relOdd L, (∀ x, oddL L (T' x) = T (oddL L x)) ∧
      (IsCompactOperator T → IsCompactOperator T') := by
  refine ⟨((T ∘L oddL L).codRestrict (sector 1 L 2) h1).codRestrict (relOdd L) h2, fun x => rfl,
    fun h => ?_⟩
  have h3 : IsCompactOperator (T ∘L oddL L) := h.comp_clm (oddL L)
  have h4 : IsCompactOperator ((T ∘L oddL L).codRestrict (sector 1 L 2) h1) :=
    h3.codRestrict (V := sector 1 L 2) h1 isClosed_sector
  exact h4.codRestrict (V := relOdd L) h2 isClosed_relOdd

/-- An element with given coefficients `±1` on the modes `±(j,-j)`. -/
theorem exists_odd_mode (m : ℕ) : ∃ x : relOdd L, ∀ k : ℕ,
    coeff (oddL L x) (diag (k + 1 : ℕ)) = if k = m then 1 else 0 := by
  classical
  set c : (Fin 2 → Mode 1) → ℂ := fun K =>
    (if K = diag (m + 1 : ℕ) then 1 else 0) - if K = diag (-(m + 1 : ℕ)) then 1 else 0 with hc
  obtain ⟨f, hf⟩ := C.exists_coeff_eq (d := 1) (L := L) (n := 2) (c := c) (by
    refine summable_of_hasFiniteSupport (((Set.finite_singleton (diag (-(m + 1 : ℕ)))).insert
      (diag (m + 1 : ℕ))).subset fun K hK => ?_)
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    refine hK ?_
    change ‖c K‖ ^ 2 = 0
    rw [hc]
    simp only [h.1, h.2, ite_false, sub_zero, norm_zero]
    norm_num)
  have hsw (K : Fin 2 → Mode 1) (j : ℤ) : K ∘ Equiv.swap 0 1 = diag j ↔ K = diag (-j) := by
    constructor
    · intro h
      rw [← diag_swap, ← h, Function.comp_assoc]
      funext i
      simp
    · intro h
      rw [h, diag_swap, neg_neg]
  have hs : f ∈ sector 1 L 2 := by
    refine (mem_sector_two f).2 fun K => ?_
    simp only [hf, hc, hsw, neg_neg]
    ring
  refine ⟨⟨⟨f, hs⟩, fun K hK => ?_⟩, fun k => ?_⟩
  · have h (j : ℤ) : K ≠ diag j := fun h => hK (by rw [h, diag_zero_add])
    change coeff f K = 0
    rw [hf, hc]
    simp [h]
  · change coeff f _ = _
    rw [hf, hc]
    have h1 : diag ((k + 1 : ℕ) : ℤ) ≠ diag (-(m + 1 : ℕ)) := fun h => by
      have := diag_injective h
      omega
    simp only [h1, ite_false, sub_zero, diag_injective.eq_iff]
    congr 1
    simp

/-- A Hilbert space with infinitely many independent functionals has no finite Hilbert basis. -/
theorem infinite_of_functionals {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {κ : Type*} (b : HilbertBasis κ ℂ H) (φ : ℕ → H →L[ℂ] ℂ) (e : ℕ → H)
    (he : ∀ m k, φ k (e m) = if k = m then 1 else 0) : Infinite κ := by
  by_contra hκ
  rw [not_infinite_iff_finite] at hκ
  have hli : LinearIndependent ℂ e := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := congrArg (φ i) hg
    rw [map_sum, map_zero] at h1
    simpa [he, hi] using h1
  have h4 : (⊤ : Submodule ℂ H) = Submodule.span ℂ (Set.range b) := by
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    rw [← b.dense_span]
    exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
  have h5 : FiniteDimensional ℂ H := by
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    rw [← h4] at this
    exact Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℂ H) ≃ₗ[ℂ] _)
  have h6 := hli.finite
  exact not_finite ℕ

/-- The space of odd functions has infinite dimension. -/
theorem infinite_basis {κ : Type} (b : HilbertBasis κ ℂ (relOdd L)) : Infinite κ := by
  choose e he using fun m : ℕ => exists_odd_mode (L := L) m
  refine infinite_of_functionals b
    (fun k => (innerSL ℂ (C.planeBasis 1 L 2 (diag (k + 1 : ℕ)))) ∘L oddL L) e fun m k => ?_
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, C.inner_planeBasis, he]

/-- The kinetic energy of the modes. -/
@[expose] noncomputable def kinE (L : ℝ) (K : Fin 2 → Mode 1) : ℝ :=
  ∑ j, ‖momentum L (K j)‖ ^ 2 / 2

theorem tendsto_kinE : Tendsto (kinE L) cofinite atTop := by
  refine tendsto_atTop.2 fun B => ?_
  refine (C.finite_sqMom_le (d := 1) (L := L) (n := 2) (2 * B)).subset fun K hK => ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hK ⊢
  have h : C.sqMom L K = 2 * kinE L K := by
    simp only [C.sqMom, kinE, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]; linarith

/-- **The eigenbasis** for the cosine potential. -/
theorem exists_cos_basis (v : ℝ) : ∃ (b : HilbertBasis ℕ ℂ (relOdd L)) (E : ℕ → ℝ),
    Tendsto E atTop atTop ∧ ∀ j, IsCosEigen v (E j) (oddL L (b j)) := by
  set s : ℝ := |v| + 1 with hs
  have hs0 : 0 < s := by positivity
  have hkin (K : Fin 2 → Mode 1) : 0 ≤ kinE L K := by unfold kinE; positivity
  set w : (Fin 2 → Mode 1) → ℝ := fun K => (√(kinE L K + s))⁻¹ with hw
  have hw0 (K) : 0 < w K := by have := hkin K; positivity
  have hw2 (K) : w K * w K = (kinE L K + s)⁻¹ := by
    rw [hw, ← mul_inv, Real.mul_self_sqrt (by have := hkin K; positivity)]
  set q₀ : ℝ := (√s)⁻¹ with hq₀
  have hq0 : 0 < q₀ := by positivity
  have hq2 : q₀ * q₀ = s⁻¹ := by rw [hq₀, ← mul_inv, Real.mul_self_sqrt hs0.le]
  have hwq (K) : w K ≤ q₀ := by
    have := hkin K
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by linarith))
  have hwn (K) : ‖(w K : ℂ)‖ ≤ q₀ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw0 K)]; exact hwq K
  obtain ⟨S, hSc, hScomp⟩ := C.exists_multiplier (d := 1) (L := L) (n := 2) (fun K => (w K : ℂ)) hwn
  have hScompact : IsCompactOperator S := by
    refine hScomp ?_
    have h1 : Tendsto w cofinite (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ s tendsto_kinE))
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    rwa [Complex.ofReal_zero] at h2
  have hSsym (f g : L2 1 L 2) : ⟪S f, g⟫_ℂ = ⟪f, S g⟫_ℂ := by
    rw [← (C.planeBasis 1 L 2).tsum_inner_mul_inner, ← (C.planeBasis 1 L 2).tsum_inner_mul_inner]
    refine tsum_congr fun K => ?_
    rw [← inner_conj_symm (S f), ← inner_conj_symm f, C.inner_planeBasis, C.inner_planeBasis,
      C.inner_planeBasis, C.inner_planeBasis, hSc, hSc, map_mul, Complex.conj_ofReal]
    ring
  have hSn (f : L2 1 L 2) : ‖S f‖ ≤ q₀ * ‖f‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    refine hasSum_le (fun K => ?_) (C.hasSum_norm_coeff_sq (S f))
      ((C.hasSum_norm_coeff_sq f).mul_left (q₀ ^ 2))
    rw [hSc, norm_mul, mul_pow]
    gcongr
    exact hwn K
  have hwswap (K : Fin 2 → Mode 1) : w (K ∘ Equiv.swap 0 1) = w K := by
    simp [hw, kinE, Fin.sum_univ_two, add_comm]
  obtain ⟨S', hS', hS'c⟩ := exists_restrict (L := L) S (fun x => by
    refine (mem_sector_two _).2 fun K => ?_
    rw [hSc, hSc, hwswap, (mem_sector_two _).1 (oddL_mem x)]
    ring) (fun x K hK => by rw [hSc, coeff_oddL x hK, mul_zero])
  obtain ⟨V', hV', -⟩ := exists_restrict (L := L) (C.mulOp (cosW v L)) (fun x => by
    refine (mem_sector_two _).2 fun K => ?_
    have e1 : K ∘ Equiv.swap 0 1 + diag 1 = (K - diag 1) ∘ Equiv.swap 0 1 := by
      have h := diag_swap 1
      funext i
      have h' := congrFun h i
      simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply] at h' ⊢
      rw [h', sub_eq_add_neg]
      congr 1
      funext a
      fin_cases i <;> simp [diag]
    have e2 : K ∘ Equiv.swap 0 1 - diag 1 = (K + diag 1) ∘ Equiv.swap 0 1 := by
      have h := diag_swap 1
      funext i
      have h' := congrFun h i
      simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply] at h' ⊢
      rw [h', sub_eq_add_neg]
      congr 1
      funext a
      fin_cases i <;> simp [diag]
    rw [coeff_cos, coeff_cos, e1, e2, (mem_sector_two _).1 (oddL_mem x),
      (mem_sector_two _).1 (oddL_mem x)]
    ring) (fun x K hK => by
      have h1 := diag_zero_add 1
      rw [coeff_cos, coeff_oddL x, coeff_oddL x, add_zero, mul_zero]
      · rw [Pi.sub_apply, Pi.sub_apply, sub_add_sub_comm, h1, sub_zero]; exact hK
      · rw [Pi.add_apply, Pi.add_apply, add_add_add_comm, h1, add_zero]; exact hK)
  obtain ⟨b, μ, hμ, hμ0, hb⟩ := exists_perturbed_eigenbasis (H := relOdd L) S' V' (hS'c hScompact)
    (fun x y => by rw [← inner_oddL, ← inner_oddL, hS', hS', hSsym])
    (fun x y => by rw [← inner_oddL, ← inner_oddL, hV', hV', C.inner_mulOp_symm])
    (fun x hx => oddL_injective (by
      have h1 : S (oddL L x) = 0 := by rw [← hS', hx, map_zero]
      rw [map_zero]
      refine C.ext_coeff fun K => ?_
      have h2 := hSc (oddL L x) K
      rw [h1, C.coeff_zero] at h2
      rw [C.coeff_zero]
      exact (mul_eq_zero.1 h2.symm).resolve_left (Complex.ofReal_ne_zero.2 (hw0 K).ne')))
    (q := |v| * s⁻¹) (by positivity) (by rw [mul_inv_lt_iff₀ hs0]; linarith)
    (fun x => by
      rw [← norm_oddL, hS', hV', hS']
      have h1 := C.norm_mulOp_apply_le (.of_forall (abs_cosW_le v)) (S (oddL L x))
      rw [abs_abs] at h1
      calc _ ≤ q₀ * (|v| * (q₀ * ‖x‖)) := (hSn _).trans (by
              gcongr
              refine h1.trans ?_
              gcongr
              rw [← norm_oddL x]
              exact hSn _)
        _ = _ := by rw [← hq2]; ring)
    (fun b' => infinite_basis b')
  refine ⟨b, fun j => (μ j)⁻¹ - s, ?_, fun j => ?_⟩
  · exact tendsto_atTop_add_const_right _ (-s) (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hμ0, .of_forall hμ⟩))
  · rw [isCosEigen_iff]
    intro K
    have h1 := congrArg (fun x => coeff (oddL L x) K) (hb j)
    simp only [hS', hSc, map_sub, map_smul, C.coeff_smul, C.coeff_sub, hV'] at h1
    have h2 : ((w K : ℂ) * w K) * (kinE L K + s) = 1 := by
      have h3 : w K * w K * (kinE L K + s) = 1 := by
        rw [hw2, inv_mul_cancel₀ (by have := hkin K; positivity)]
      exact_mod_cast h3
    have h3 : (μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hμ j).ne'
    change ((kinE L K : ℝ) : ℂ) * _ + _ = _
    push_cast
    set c := coeff (oddL L (b j)) K
    set u := coeff (C.mulOp (cosW v L) (oddL L (b j))) K
    have h4 : (kinE L K + s) * ((μ j : ℂ) * c) = c - μ j * u := by
      rw [h1]
      linear_combination (c - μ j * u) * h2
    field_simp
    linear_combination h4

/-- The first part of the example, in the two-particle sector. -/
theorem exists_cos_eigenbasis (v : ℝ) : ∃ (b : ℕ → sector 1 L 2) (E : ℕ → ℝ), Orthonormal ℂ b ∧
    (Submodule.span ℂ (Set.range b)).topologicalClosure = relOdd L ∧ Tendsto E atTop atTop ∧
    ∀ j, IsCosEigen v (E j) (b j : L2 1 L 2) := by
  obtain ⟨b, E, hE, hb⟩ := exists_cos_basis (L := L) v
  refine ⟨fun j => (b j : sector 1 L 2), E,
    b.orthonormal.comp_linearIsometry (relOdd L).subtypeₗᵢ, le_antisymm ?_ fun x hx => ?_, hE, hb⟩
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) isClosed_relOdd
    rintro _ ⟨j, rfl⟩
    exact (b j).2
  · have h1 := (b.hasSum_repr ⟨x, hx⟩).mapL (relOdd L).subtypeL
    refine mem_closure_of_tendsto h1 (.of_forall fun t => ?_)
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end NYMomentum.M

end
