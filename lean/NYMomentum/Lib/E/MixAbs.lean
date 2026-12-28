module

public import NYMomentum.Lib.E.TraceState
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Averages of positive operators of trace one

A norm continuous family of positive operators of trace one, averaged with a probability measure, is
a positive operator of trace one, and its state is the average of the states.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator of trace one is the norm convergent sum of rank one operators. -/
theorem hasSum_rankOne {T : H →L[ℂ] H} {ι : Type*} {v : ι → H} (hn : Summable fun i => ‖v i‖ ^ 2)
    (hv : ∀ X : H →L[ℂ] H, HasSum (fun i => ⟪v i, X (v i)⟫_ℂ) (T ∘L X).trace) :
    HasSum (fun i => InnerProductSpace.rankOne ℂ (v i) (v i)) T := by
  have hs : Summable fun i => InnerProductSpace.rankOne ℂ (v i) (v i) := by
    refine Summable.of_norm (hn.congr fun i => ?_)
    rw [InnerProductSpace.norm_rankOne, sq]
  have h2 : ∑' i, InnerProductSpace.rankOne ℂ (v i) (v i) = T := by
    ext1 x
    refine ext_inner_left ℂ fun y => ?_
    have h3 := (hs.hasSum.mapL (ContinuousLinearMap.apply ℂ H x)).mapL (innerSL ℂ y)
    have h4 := hv (InnerProductSpace.rankOne ℂ x y)
    rw [InnerProductSpace.comp_rankOne, ContinuousLinearMap.trace_rankOne] at h4
    refine h3.unique (h4.congr_fun fun i => ?_)
    simp only [ContinuousLinearMap.apply_apply, InnerProductSpace.rankOne_apply,
      innerSL_apply_apply, inner_smul_right]
    ring
  rw [← h2]
  exact hs.hasSum

/-- The norm of a positive operator of trace one is at most one. -/
theorem norm_le_one_of_trace {T : H →L[ℂ] H} (hT : T.IsPositive) (h1 : T.positiveTrace = 1) :
    ‖T‖ ≤ 1 := by
  obtain ⟨ι, _, v, hn, hv⟩ := exists_vectors hT h1
  rw [← (hasSum_rankOne hn.summable hv).tsum_eq]
  refine tsum_of_norm_bounded hn fun i => ?_
  rw [InnerProductSpace.norm_rankOne, sq]

/-- Conjugation with a strongly continuous family of isometries is norm continuous. -/
theorem continuous_conj {Y : Type*} [TopologicalSpace Y] {T : H →L[ℂ] H} (hT : T.IsPositive)
    (h1 : T.positiveTrace = 1) {U V : Y → H →L[ℂ] H} (hU : ∀ x, Continuous fun t => U t x)
    (hn : ∀ t x, ‖U t x‖ = ‖x‖) (hV : ∀ t, V t = (U t).adjoint) :
    Continuous fun t => U t ∘L T ∘L V t := by
  obtain ⟨ι, _, v, hvn, hv⟩ := exists_vectors hT h1
  have hs := hasSum_rankOne hvn.summable hv
  have h2 : ∀ t, HasSum (fun i => InnerProductSpace.rankOne ℂ (U t (v i)) (U t (v i)))
      (U t ∘L T ∘L V t) := by
    intro t
    have h3 := (hs.mapL ((ContinuousLinearMap.compL ℂ H H H).flip (V t))).mapL
      (ContinuousLinearMap.compL ℂ H H H (U t))
    refine h3.congr_fun fun i => ?_
    ext x
    simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul]
    rw [hV, ContinuousLinearMap.adjoint_inner_right]
  rw [show (fun t => U t ∘L T ∘L V t) = fun t => ∑' i, InnerProductSpace.rankOne ℂ
    (U t (v i)) (U t (v i)) from funext fun t => (h2 t).tsum_eq.symm]
  refine continuous_tsum (fun i => ?_) hvn.summable fun i t => ?_
  · exact (StrongDual.smulRightL ℂ H H).continuous₂.comp
      (((innerSL ℂ (E := H)).continuous.comp (hU (v i))).prodMk (hU (v i)))
  · rw [InnerProductSpace.norm_rankOne, hn, sq]

omit [CompleteSpace H] in
/-- Diagonal matrix elements of a positive operator are nonnegative real numbers. -/
theorem inner_pos_self {T : H →L[ℂ] H} (hT : T.IsPositive) (x : H) :
    ⟪x, T x⟫_ℂ = ((⟪x, T x⟫_ℂ).re : ℂ) ∧ 0 ≤ (⟪x, T x⟫_ℂ).re := by
  have h := hT.inner_nonneg_right x
  rw [Complex.nonneg_iff] at h
  exact ⟨Complex.ext rfl h.2.symm, h.1⟩

/-- The Cauchy-Schwarz inequality for a positive operator. -/
theorem norm_inner_pos_le {T : H →L[ℂ] H} (hT : T.IsPositive) (x y : H) :
    ‖⟪x, T y⟫_ℂ‖ ≤ (⟪x, T x⟫_ℂ).re + (⟪y, T y⟫_ℂ).re := by
  obtain ⟨S, rfl⟩ := ContinuousLinearMap.isPositive_iff_exists_eq_adjoint_comp_self.1 hT
  have h : ∀ u w : H, ⟪u, (S.adjoint ∘L S) w⟫_ℂ = ⟪S u, S w⟫_ℂ := fun u w =>
    ContinuousLinearMap.adjoint_inner_right _ _ _
  have h2 : ∀ u : H, (⟪S u, S u⟫_ℂ).re = ‖S u‖ ^ 2 := fun u => by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h, h, h, h2, h2]
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖S x‖ - ‖S y‖), sq_nonneg (‖S x‖), sq_nonneg (‖S y‖)]

section Average

variable {Y : Type*} [MeasurableSpace Y] (κ : Measure Y) {T : Y → H →L[ℂ] H}

/-- The family is integrable. -/
theorem integrable_state [TopologicalSpace Y] [SecondCountableTopology Y] [OpensMeasurableSpace Y]
    [IsProbabilityMeasure κ] (hc : Continuous T) (hp : ∀ t, (T t).IsPositive)
    (h1 : ∀ t, (T t).positiveTrace = 1) : Integrable T κ :=
  Integrable.of_bound hc.aestronglyMeasurable 1
    (ae_of_all _ fun t => norm_le_one_of_trace (hp t) (h1 t))

/-- Matrix elements of the average. -/
theorem inner_avg {T : Y → H →L[ℂ] H} (hi : Integrable T κ) (x y : H) :
    Integrable (fun t => ⟪x, T t y⟫_ℂ) κ ∧
      ⟪x, (∫ t, T t ∂κ) y⟫_ℂ = ∫ t, ⟪x, T t y⟫_ℂ ∂κ :=
  ⟨((innerSL ℂ x) ∘L (ContinuousLinearMap.apply ℂ H y)).integrable_comp hi,
    (((innerSL ℂ x) ∘L (ContinuousLinearMap.apply ℂ H y)).integral_comp_comm hi).symm⟩

/-- Real parts of matrix elements are integrable. -/
theorem integrable_re (hi : Integrable T κ) (x y : H) :
    Integrable (fun t => (⟪x, T t y⟫_ℂ).re) κ := (inner_avg κ hi x y).1.re

/-- Diagonal matrix elements of the average. -/
theorem inner_avg_self (hi : Integrable T κ) (hp : ∀ t, (T t).IsPositive) (x : H) :
    ⟪x, (∫ t, T t ∂κ) x⟫_ℂ = ((∫ t, (⟪x, T t x⟫_ℂ).re ∂κ : ℝ) : ℂ) := by
  rw [(inner_avg κ hi x x).2, ← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun t => (inner_pos_self (hp t) x).1)

/-- The average is positive. -/
theorem isPositive_avg (hi : Integrable T κ) (hp : ∀ t, (T t).IsPositive) :
    (∫ t, T t ∂κ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  rw [← inner_conj_symm, inner_avg_self κ hi hp, Complex.conj_ofReal]
  exact ⟨rfl, integral_nonneg fun t => (inner_pos_self (hp t) x).2⟩

variable {ι : Type*} [Countable ι] [IsProbabilityMeasure κ]

/-- The average has trace one. -/
theorem positiveTrace_avg (b : HilbertBasis ι ℂ H) (hi : Integrable T κ)
    (hp : ∀ t, (T t).IsPositive) (h1 : ∀ t, (T t).positiveTrace = 1) :
    (∫ t, T t ∂κ).positiveTrace = 1 := by
  have h2 : ∀ i, ENNReal.ofReal (RCLike.re ⟪b i, (∫ t, T t ∂κ) (b i)⟫_ℂ) =
      ∫⁻ t, ENNReal.ofReal (⟪b i, T t (b i)⟫_ℂ).re ∂κ := by
    intro i
    rw [inner_avg_self κ hi hp, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_re κ hi (b i) (b i)) (ae_of_all _ fun t => (inner_pos_self (hp t) (b i)).2)]
    rfl
  rw [(isPositive_avg κ hi hp).positiveTrace_eq_tsum b, tsum_congr h2, ← lintegral_tsum]
  · have h3 : ∀ t, ∑' i, ENNReal.ofReal (⟪b i, T t (b i)⟫_ℂ).re = 1 := fun t => by
      rw [← h1 t, (hp t).positiveTrace_eq_tsum b]
      rfl
    simp_rw [h3]
    simp
  · intro i
    exact (integrable_re κ hi (b i) (b i)).aestronglyMeasurable.aemeasurable.ennreal_ofReal

/-- **The state of the average is the average of the states.** -/
theorem trace_avg (b : HilbertBasis ι ℂ H) (hi : Integrable T κ)
    (hp : ∀ t, (T t).IsPositive) (h1 : ∀ t, (T t).positiveTrace = 1) (X : H →L[ℂ] H) :
    ((∫ t, T t ∂κ) ∘L X).trace = ∫ t, (T t ∘L X).trace ∂κ := by
  have hP := isPositive_avg κ hi hp
  have hm : ∀ {S : H →L[ℂ] H}, S.IsPositive → S.positiveTrace = 1 →
      S ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    fun hS h => hS.mem_traceClass_iff_positiveTrace_ne_top.2 (by rw [h]; simp)
  have hmX : ∀ {S : H →L[ℂ] H}, S.IsPositive → S.positiveTrace = 1 → S ∘L X ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    fun hS h => TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule (hm hS h) X
  have h2 := ContinuousLinearMap.hasSum_inner_apply_trace b
    (hmX hP (positiveTrace_avg κ b hi hp h1))
  have h3 : ∀ t, HasSum (fun i => ⟪b i, (T t ∘L X) (b i)⟫_ℂ) (T t ∘L X).trace := fun t =>
    ContinuousLinearMap.hasSum_inner_apply_trace b (hmX (hp t) (h1 t))
  have h4 : ∀ i, ⟪b i, ((∫ t, T t ∂κ) ∘L X) (b i)⟫_ℂ = ∫ t, ⟪b i, (T t ∘L X) (b i)⟫_ℂ ∂κ :=
    fun i => (inner_avg κ hi (b i) (X (b i))).2
  have hXm : X.adjoint ∘L (∫ t, T t ∂κ) ∘L X ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule _
      (hmX hP (positiveTrace_avg κ b hi hp h1))
  have h5 := (Complex.hasSum_iff _ _).1 (ContinuousLinearMap.hasSum_inner_apply_trace b
    (hm hP (positiveTrace_avg κ b hi hp h1))) |>.1.summable
  have h6 := (Complex.hasSum_iff _ _).1 (ContinuousLinearMap.hasSum_inner_apply_trace b hXm)
    |>.1.summable
  have h7 : ∀ x : H, (⟪x, (∫ t, T t ∂κ) x⟫_ℂ).re = ∫ t, (⟪x, T t x⟫_ℂ).re ∂κ := fun x => by
    rw [inner_avg_self κ hi hp, Complex.ofReal_re]
  have h8 := hasSum_integral_of_summable_integral_norm (μ := κ)
    (F := fun i t => ⟪b i, (T t ∘L X) (b i)⟫_ℂ) (fun i => (inner_avg κ hi (b i) (X (b i))).1) (by
      refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun t => norm_nonneg _)
        (fun i => ?_) (h5.add h6)
      have e : ⟪b i, (X.adjoint ∘L (∫ t, T t ∂κ) ∘L X) (b i)⟫_ℂ =
          ⟪X (b i), (∫ t, T t ∂κ) (X (b i))⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _
      rw [e, h7, h7, ← integral_add (integrable_re κ hi (b i) (b i))
        (integrable_re κ hi (X (b i)) (X (b i)))]
      exact integral_mono (inner_avg κ hi (b i) (X (b i))).1.norm
        ((integrable_re κ hi (b i) (b i)).add (integrable_re κ hi (X (b i)) (X (b i))))
        fun t => norm_inner_pos_le (hp t) _ _)
  simp_rw [h4] at h2
  rw [h2.unique h8]
  exact integral_congr_ae (ae_of_all _ fun t => (h3 t).tsum_eq)

end Average

end NYMomentum.E

end
