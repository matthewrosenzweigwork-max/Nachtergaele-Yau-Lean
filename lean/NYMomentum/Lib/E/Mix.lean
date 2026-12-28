module

public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Lib.A.Evolution
public import NYMomentum.Lib.B.SectorTrace
public import NYMomentum.Lib.E.MixAbs
public import NYMomentum.Lib.E.OpTerms
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Averages in time of an evolved density matrix

For a probability measure `κ` on the time axis, `∫ Γ_t dκ(t)` is a density matrix, and its state is
the average of the states of `Γ_t`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- The `L²` spaces over the configurations are second countable. -/
theorem secondCountable_L2 (d n : ℕ) (L : ℝ) [Fact (0 < L)] :
    SecondCountableTopology (L2 d L n) := by
  have h1 : IsSeparable (volume : Measure (Fin n → Fin d → AddCircle L)) :=
    isSeparable_of_sigmaFinite _
  have h2 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have h3 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by simp⟩
  exact Lp.SecondCountableTopology (X := Fin n → Fin d → AddCircle L) (E := ℂ)

/-- Fock space has a countable Hilbert basis. -/
theorem exists_countable_basis (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    ∃ (ι : Type) (_ : Countable ι), Nonempty (HilbertBasis ι ℂ (Fock d L)) := by
  obtain ⟨ι, c, b, hb⟩ := exists_fockBasis d L
  have h : ∀ m, Countable (ι m) := by
    intro m
    have h1 := secondCountable_L2 d m L
    have ho : Orthonormal ℂ (c m) := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · have := b.orthonormal.1 ⟨m, i⟩
        rwa [hb, lp.norm_single (by simp)] at this
      · have := b.orthonormal.2 (i := ⟨m, i⟩) (j := ⟨m, j⟩) (by simpa using hij)
        simp only [hb] at this
        rwa [inner_single, lp.single_apply_self] at this
    exact ho.countable_of_separableSpace
  exact ⟨_, inferInstance, ⟨b⟩⟩

/-- The trace against a conjugated operator, in a general Hilbert space. -/
theorem trace_conj_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsPositive) (h1 : T.positiveTrace = 1)
    (U V X : H →L[ℂ] H) : ((U ∘L T ∘L V) ∘L X).trace = (T ∘L (V ∘L X ∘L U)).trace := by
  have hm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    hT.mem_traceClass_iff_positiveTrace_ne_top.2 (by rw [h1]; simp)
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.trace_comp_comm _
      (TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule hm _)]
  simp only [ContinuousLinearMap.comp_assoc]

/-- The operator of the evolved density matrix. -/
theorem evolve_op (Γ : DensityMatrix d L) (W : Interaction d R) (t : ℝ) :
    (Γ.evolve W t).op = propagator W t ∘L Γ.op ∘L propagator W (-t) := rfl

/-- The vectors of the evolved density matrix. -/
theorem hasSum_evolve (W : Interaction d R) {Γ : DensityMatrix d L} {ι : Type}
    {v : ι → Fock d L} (hv : ∀ X : Op d L, HasSum (fun i => ⟪v i, X (v i)⟫_ℂ) (st Γ X)) (t : ℝ)
    (X : Op d L) : HasSum (fun i => ⟪propagator W t (v i), X (propagator W t (v i))⟫_ℂ)
      (st (Γ.evolve W t) X) := by
  have h1 : st (Γ.evolve W t) X = st Γ (propagator W (-t) ∘L X ∘L propagator W t) := by
    rw [st_apply, st_apply, evolve_op]
    exact trace_conj_comp Γ.pos Γ.trace_one _ _ _
  rw [h1]
  refine (hv _).congr_fun fun i => ?_
  rw [← A.adjoint_propagator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

variable (κ : Measure ℝ) [IsProbabilityMeasure κ]

/-- The evolved density matrix is integrable in time. -/
theorem integrable_evolve_op (Γ : DensityMatrix d L) (W : Interaction d R) :
    Integrable (fun t => (Γ.evolve W t).op) κ :=
  integrable_state κ (continuous_conj Γ.pos Γ.trace_one (A.continuous_propagator_apply W)
    (A.norm_propagator_apply W) fun t => (A.adjoint_propagator W t).symm)
    (fun t => (Γ.evolve W t).pos) fun t => (Γ.evolve W t).trace_one

/-- **The time average of an evolved density matrix.** -/
def mix (Γ : DensityMatrix d L) (W : Interaction d R) : DensityMatrix d L where
  op := ∫ t, (Γ.evolve W t).op ∂κ
  pos := isPositive_avg κ (integrable_evolve_op κ Γ W) fun t => (Γ.evolve W t).pos
  trace_one := by
    obtain ⟨ι, _, ⟨b⟩⟩ := exists_countable_basis d L
    exact positiveTrace_avg κ b (integrable_evolve_op κ Γ W) (fun t => (Γ.evolve W t).pos)
      fun t => (Γ.evolve W t).trace_one

/-- **The state of the time average.** -/
theorem st_mix (Γ : DensityMatrix d L) (W : Interaction d R) (X : Op d L) :
    st (mix κ Γ W) X = ∫ t, st (Γ.evolve W t) X ∂κ := by
  obtain ⟨ι, _, ⟨b⟩⟩ := exists_countable_basis d L
  exact trace_avg κ b (integrable_evolve_op κ Γ W) (fun t => (Γ.evolve W t).pos)
    (fun t => (Γ.evolve W t).trace_one) X

/-- Expectations of the evolved state are continuous in time. -/
theorem continuous_st_evolve (Γ : DensityMatrix d L) (W : Interaction d R) (X : Op d L) :
    Continuous fun t => st (Γ.evolve W t) X := by
  obtain ⟨ι, _, v, hn, hv⟩ := exists_vec Γ
  have h : ∀ t, ∑' i, ⟪propagator W t (v i), X (propagator W t (v i))⟫_ℂ = st (Γ.evolve W t) X :=
    fun t => (hasSum_evolve W hv t X).tsum_eq
  rw [show (fun t => st (Γ.evolve W t) X) = _ from funext fun t => (h t).symm]
  refine continuous_tsum (fun i => ?_) (hn.summable.mul_left ‖X‖) fun i t => ?_
  · have hc := A.continuous_propagator_apply W (v i)
    exact hc.inner (X.continuous.comp hc)
  · calc ‖⟪propagator W t (v i), X (propagator W t (v i))⟫_ℂ‖
        ≤ ‖propagator W t (v i)‖ * (‖X‖ * ‖propagator W t (v i)‖) :=
          (norm_inner_le_norm _ _).trans (by gcongr; exact X.le_opNorm _)
      _ = ‖X‖ * ‖v i‖ ^ 2 := by rw [A.norm_propagator_apply]; ring

/-- Expectations of the evolved state are integrable in time. -/
theorem integrable_st_evolve (Γ : DensityMatrix d L) (W : Interaction d R) (X : Op d L) :
    Integrable (fun t => st (Γ.evolve W t) X) κ :=
  Integrable.of_bound (continuous_st_evolve Γ W X).aestronglyMeasurable ‖X‖
    (ae_of_all _ fun _ => norm_st_le _ X)

/-- Occupation numbers of the time average. -/
theorem N_mix (Γ : DensityMatrix d L) (W : Interaction d R) (k : Mode d) :
    (mix κ Γ W).N k = ∫ t, (Γ.evolve W t).N k ∂κ := by
  have h := st_mix κ Γ W (occupation L k)
  simp_rw [st_occupation] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- Occupation numbers are continuous in time. -/
theorem continuous_N_evolve (Γ : DensityMatrix d L) (W : Interaction d R) (k : Mode d) :
    Continuous fun t => (Γ.evolve W t).N k := by
  have h := Complex.continuous_re.comp (continuous_st_evolve Γ W (occupation L k))
  refine h.congr fun t => ?_
  rw [Function.comp_apply, st_occupation, Complex.ofReal_re]

/-- Occupation numbers of the time average, in `ℝ≥0∞`. -/
theorem ofReal_N_mix (Γ : DensityMatrix d L) (W : Interaction d R) (k : Mode d) :
    ENNReal.ofReal ((mix κ Γ W).N k) = ∫⁻ t, ENNReal.ofReal ((Γ.evolve W t).N k) ∂κ := by
  rw [N_mix, ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun t => N_nonneg _ k)]
  refine Integrable.of_bound (continuous_N_evolve Γ W k).aestronglyMeasurable 1
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (N_nonneg _ k)]
  exact N_le_one _ k

end NYMomentum.E

end
