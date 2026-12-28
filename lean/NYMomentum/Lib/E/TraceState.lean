module

public import NYMomentum.Defs.DensityMatrix
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace

/-!
# A density matrix as a countable mixture of vector states

For a positive operator `T` of trace one there are countably many vectors `vᵢ` with `∑ ‖vᵢ‖² = 1` and
`Tr(T X) = ∑ᵢ ⟪vᵢ, X vᵢ⟫` for every bounded `X`. Hence `X ↦ Tr(T X)` is a state.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator of trace one is a countable mixture of vector states. -/
theorem exists_vectors {T : H →L[ℂ] H} (hT : T.IsPositive) (h1 : T.positiveTrace = 1) :
    ∃ (ι : Type u) (_ : Countable ι) (v : ι → H), HasSum (fun i => ‖v i‖ ^ 2) 1 ∧
      ∀ X : H →L[ℂ] H, HasSum (fun i => ⟪v i, X (v i)⟫_ℂ) (T ∘L X).trace := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  set S : H →L[ℂ] H := cfc Real.sqrt T with hS
  have hSS : S.adjoint ∘L S = T := hT.adjoint_comp_cfc_sqrt
  have hSa : S.adjoint = S := (cfc_predicate Real.sqrt T : IsSelfAdjoint S)
  have hE : S.hilbertSchmidtEnergy b = 1 := by
    rw [hS, hT.hilbertSchmidtEnergy_cfc_sqrt b, ← hT.positiveTrace_eq_nuclearENorm, h1]
  have hSm : S ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge
      H H).finiteSubmodule :=
    (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff S b).2 (by rw [hE]; simp)
  have hXS : ∀ X : H →L[ℂ] H, X ∘L S ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt
      ℂ).operatorGauge H H).finiteSubmodule := fun X =>
    TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule X hSm
  have hSX : ∀ X : H →L[ℂ] H, S ∘L X ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt
      ℂ).operatorGauge H H).finiteSubmodule := fun X =>
    TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule hSm X
  have key : ∀ X : H →L[ℂ] H,
      HasSum (fun i => ⟪S (b i), X (S (b i))⟫_ℂ) (T ∘L X).trace := by
    intro X
    have h := ContinuousLinearMap.hasSum_inner_apply_apply_trace_adjoint_comp hSm (hXS X) b
    have e : (S.adjoint ∘L (X ∘L S)).trace = (T ∘L X).trace := by
      rw [← hSS, hSa]
      exact ContinuousLinearMap.trace_comp_comm_of_mem_hilbertSchmidt (hSX X) hSm
    rw [e] at h
    exact h
  have hn : HasSum (fun i => ‖S (b i)‖ ^ 2) 1 := by
    have h := key (ContinuousLinearMap.id ℂ H)
    have e : (T ∘L ContinuousLinearMap.id ℂ H).trace = 1 := by
      rw [ContinuousLinearMap.comp_id, hT.trace_eq_toReal_positiveTrace, h1]; simp
    rw [e] at h
    refine (Complex.hasSum_iff _ _).1 h |>.1.congr_fun ?_
    intro i
    simp only [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  set s : Set w := Function.support fun i => ‖S (b i)‖ ^ 2 with hs
  have hsc : s.Countable := hn.summable.countable_support
  have h0 : ∀ i ∉ s, S (b i) = 0 := fun i hi => by
    simpa [hs] using hi
  refine ⟨s, hsc.to_subtype, fun i => S (b i), ?_, fun X => ?_⟩
  · exact (hasSum_subtype_iff_of_support_subset (s := s) subset_rfl).2 hn
  · refine (hasSum_subtype_iff_of_support_subset (s := s) (f := fun i => ⟪S (b i), X (S (b i))⟫_ℂ)
      ?_).2 (key X)
    intro i hi
    by_contra h
    exact hi (by simp [h0 i h])

/-- `|Tr(T X)| ≤ ‖X‖` for a positive operator of trace one. -/
theorem norm_trace_comp_le {T : H →L[ℂ] H} (hT : T.IsPositive) (h1 : T.positiveTrace = 1)
    (X : H →L[ℂ] H) : ‖(T ∘L X).trace‖ ≤ ‖X‖ := by
  obtain ⟨ι, _, v, hv, hX⟩ := exists_vectors hT h1
  have hs : HasSum (fun i => ‖X‖ * ‖v i‖ ^ 2) ‖X‖ := by simpa using hv.mul_left ‖X‖
  rw [← (hX X).tsum_eq]
  refine tsum_of_norm_bounded hs fun i => ?_
  calc ‖⟪v i, X (v i)⟫_ℂ‖ ≤ ‖v i‖ * ‖X (v i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖v i‖ * (‖X‖ * ‖v i‖) := by gcongr; exact X.le_opNorm _
    _ = ‖X‖ * ‖v i‖ ^ 2 := by ring

/-- The state `X ↦ Tr(T X)`. -/
def trS (T : H →L[ℂ] H) (hT : T.IsPositive) (h1 : T.positiveTrace = 1) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X => (T ∘L X).trace
      map_add' := fun X Y => by
        obtain ⟨ι, _, v, -, hX⟩ := exists_vectors hT h1
        refine (hX (X + Y)).unique (((hX X).add (hX Y)).congr_fun fun i => ?_)
        exact inner_add_right (v i) (X (v i)) (Y (v i))
      map_smul' := fun c X => by
        rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.trace_smul]; rfl } 1
    fun X => by rw [one_mul]; exact norm_trace_comp_le hT h1 X

/-- The state applied. -/
theorem trS_apply (T : H →L[ℂ] H) (hT : T.IsPositive) (h1 : T.positiveTrace = 1)
    (X : H →L[ℂ] H) : trS T hT h1 X = (T ∘L X).trace := rfl

/-- The state is normalized. -/
theorem trS_one (T : H →L[ℂ] H) (hT : T.IsPositive) (h1 : T.positiveTrace = 1) :
    trS T hT h1 1 = 1 := by
  rw [trS_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, hT.trace_eq_toReal_positiveTrace, h1]; simp

/-- The state is positive. -/
theorem trS_star_mul_self (T : H →L[ℂ] H) (hT : T.IsPositive) (h1 : T.positiveTrace = 1)
    (X : H →L[ℂ] H) : 0 ≤ (trS T hT h1 (star X * X)).re ∧ (trS T hT h1 (star X * X)).im = 0 := by
  obtain ⟨ι, _, v, -, hX⟩ := exists_vectors hT h1
  have h := hX (star X * X)
  have e : ∀ i, ⟪v i, (star X * X) (v i)⟫_ℂ = ((‖X (v i)‖ ^ 2 : ℝ) : ℂ) := fun i => by
    change ⟪v i, X.adjoint (X (v i))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  simp only [e] at h
  have h' := (Complex.hasSum_iff _ _).1 h
  rw [trS_apply]
  refine ⟨h'.1.nonneg fun i => ?_, h'.2.unique ?_⟩
  · rw [Complex.ofReal_re]; positivity
  · simp only [Complex.ofReal_im]; exact hasSum_zero

end NYMomentum.E

end
