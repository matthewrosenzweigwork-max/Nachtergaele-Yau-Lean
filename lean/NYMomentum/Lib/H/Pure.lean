module

public import NYMomentum.Lib.A.Evolution
public import NYMomentum.Lib.A.PropagatorSector
public import NYMomentum.Lib.B.Positivity
public import NYMomentum.Defs.DensityMatrixTail
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.HighMass
public import NYMomentum.Defs.IsPure

/-!
# Pure states and the tail of the momentum distribution

The occupation numbers, the tail and the exponential moments of a pure state in terms of the
Fourier coefficients of its wave function, and the evolution of a pure state.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- A pure state is the rank one projection onto its wave function. -/
theorem op_eq_rankOne {Γ : DensityMatrix d L} {ψ : sector d L n} (h : IsPure Γ n ψ) :
    Γ.op = InnerProductSpace.rankOne ℂ (lp.single 2 n ψ : Fock d L) (lp.single 2 n ψ) := by
  ext1 Ψ
  rw [h Ψ, InnerProductSpace.rankOne_apply, B.inner_single]

/-- Every unit vector of a sector defines a pure state. -/
theorem exists_isPure (ψ : sector d L n) (hψ : ‖ψ‖ = 1) :
    ∃ Γ : DensityMatrix d L, IsPure Γ n ψ := by
  have hp : (InnerProductSpace.rankOne ℂ (lp.single 2 n ψ : Fock d L) (lp.single 2 n ψ)).IsPositive :=
    InnerProductSpace.isPositive_rankOne_self _
  refine ⟨⟨_, hp, ?_⟩, fun Ψ => ?_⟩
  · rw [hp.positiveTrace_eq_nuclearENorm, ContinuousLinearMap.nuclearENorm_rankOne,
      ← ofReal_norm, lp.norm_single (by simp), hψ]
    simp
  · rw [InnerProductSpace.rankOne_apply, B.inner_single]

/-- The occupation numbers of a pure state. -/
theorem N_of_isPure {Γ : DensityMatrix d L} {ψ : sector d L n} (h : IsPure Γ n ψ) (k : Mode d) :
    Γ.N k = (⟪(lp.single 2 n ψ : Fock d L), occupation L k (lp.single 2 n ψ)⟫_ℂ).re := by
  have hs : (occupation L k).adjoint = occupation L k :=
    (B.occupation_isPositive (L := L) k).isSelfAdjoint.adjoint_eq
  have e : Γ.op ∘L occupation L k = InnerProductSpace.rankOne ℂ (lp.single 2 n ψ : Fock d L)
      (occupation L k (lp.single 2 n ψ)) := by
    ext1 Ψ
    rw [ContinuousLinearMap.comp_apply, op_eq_rankOne h, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, ← ContinuousLinearMap.adjoint_inner_left, hs]
  rw [DensityMatrix.N, e, ContinuousLinearMap.trace_rankOne, ← inner_conj_symm, Complex.conj_re]

/-- The propagator acts sector by sector. -/
theorem propagator_single (W : Interaction d R) (t : ℝ) (ψ : sector d L n) :
    propagator W t (lp.single 2 n ψ : Fock d L) = lp.single 2 n (sectorPropagator W n t ψ) := by
  refine lp.ext (funext fun j => ?_)
  rw [A.propagator_apply]
  by_cases hj : j = n
  · subst hj; rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ hj, map_zero]

/-- A pure state stays pure. -/
theorem isPure_evolve {Γ : DensityMatrix d L} {ψ : sector d L n} (h : IsPure Γ n ψ)
    (W : Interaction d R) (t : ℝ) : IsPure (Γ.evolve W t) n (sectorPropagator W n t ψ) := by
  intro Ψ
  change propagator W t (Γ.op (propagator W (-t) Ψ)) = _
  rw [op_eq_rankOne h, InnerProductSpace.rankOne_apply, map_smul, propagator_single,
    ← A.adjoint_propagator, ContinuousLinearMap.adjoint_inner_right, propagator_single,
    B.inner_single]

/-- The sector propagator is isometric. -/
theorem norm_sectorPropagator (W : Interaction d R) (t : ℝ) (ψ : sector d L n) :
    ‖sectorPropagator W n t ψ‖ = ‖ψ‖ := by
  have h := A.norm_propagator_apply W t (lp.single 2 n ψ : Fock d L)
  rwa [propagator_single, lp.norm_single (by simp), lp.norm_single (by simp)] at h

/-- Group law of the sector propagator. -/
theorem sectorPropagator_add (W : Interaction d R) (s t : ℝ) (ψ : sector d L n) :
    sectorPropagator W n (s + t) ψ = sectorPropagator W n s (sectorPropagator W n t ψ) := by
  have h := congrArg (fun Ψ : Fock d L => Ψ n)
    (DFunLike.congr_fun (A.propagator_add (L := L) W s t) (lp.single 2 n ψ))
  simp only [ContinuousLinearMap.comp_apply, propagator_single, lp.single_apply_self] at h
  exact h

/-- The sector propagator at time zero. -/
theorem sectorPropagator_zero (W : Interaction d R) (ψ : sector d L n) :
    sectorPropagator W n 0 ψ = ψ := by
  have h := congrArg (fun Ψ : Fock d L => Ψ n)
    (DFunLike.congr_fun (A.propagator_zero (L := L) W) (lp.single 2 n ψ))
  simp only [ContinuousLinearMap.id_apply, propagator_single, lp.single_apply_self] at h
  exact h

/-- The sector propagator is strongly continuous. -/
theorem continuous_sectorPropagator (W : Interaction d R) (ψ : sector d L n) :
    Continuous fun t => sectorPropagator W n t ψ := by
  have h := (lp.evalCLM ℂ (fun n : ℕ => sector d L n) 2 n).continuous.comp
    (A.continuous_propagator_apply W (lp.single 2 n ψ : Fock d L))
  refine h.congr fun t => ?_
  change (propagator W t (lp.single 2 n ψ : Fock d L)) n = _
  rw [propagator_single, lp.single_apply_self]

/-- `∑_{|p| > M} ⟪ψ, n_p ψ⟫ = ∑_K #{j : |K_j| > M} |ψ̂(K)|²`. -/
theorem tsum_tail_occupation (ψ : sector d L n) (M : ℝ) :
    ∑' k : {k : Mode d // M < ‖momentum L k‖}, ENNReal.ofReal
      (⟪(lp.single 2 n ψ : Fock d L), occupation L (k : Mode d) (lp.single 2 n ψ)⟫_ℂ).re =
      ∑' K : Fin n → Mode d, (∑ j, if M < ‖momentum L (K j)‖ then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (‖coeff (ψ : L2 d L n) K‖ ^ 2) := by
  classical
  have h (k : Mode d) : ({k : Mode d | M < ‖momentum L k‖}).indicator (fun k => ENNReal.ofReal
      (⟪(lp.single 2 n ψ : Fock d L), occupation L k (lp.single 2 n ψ)⟫_ℂ).re) k =
      ∑' K : Fin n → Mode d, (if M < ‖momentum L k‖ then (1 : ℝ≥0∞) else 0) *
        (((Finset.univ.filter fun j => K j = k).card : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (‖coeff (ψ : L2 d L n) K‖ ^ 2) := by
    by_cases hk : M < ‖momentum L k‖
    · have hs := B.hasSum_inner_occupation k ψ
      rw [Set.indicator_of_mem (show k ∈ {k : Mode d | M < ‖momentum L k‖} from hk), ← hs.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
      refine tsum_congr fun K => ?_
      rw [ite_eq_left hk, one_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    · rw [Set.indicator_of_notMem (show k ∉ {k : Mode d | M < ‖momentum L k‖} from hk)]
      simp [hk]
  have h0 := tsum_subtype {k : Mode d | M < ‖momentum L k‖} (fun k => ENNReal.ofReal
      (⟪(lp.single 2 n ψ : Fock d L), occupation L k (lp.single 2 n ψ)⟫_ℂ).re)
  refine h0.trans ?_
  rw [tsum_congr h, _root_.tsum_comm]
  refine tsum_congr fun K => ?_
  rw [ENNReal.tsum_mul_right, B.tsum_card_mul]

/-- `‖Q_M ψ‖² ≤ ∑_{|p| > M} ⟪ψ, n_p ψ⟫`. -/
theorem highMass_le_tail (ψ : sector d L n) (M : ℝ) :
    highMass (ψ : L2 d L n) M ≤ ∑' k : {k : Mode d // M < ‖momentum L k‖}, ENNReal.ofReal
      (⟪(lp.single 2 n ψ : Fock d L), occupation L (k : Mode d) (lp.single 2 n ψ)⟫_ℂ).re := by
  rw [tsum_tail_occupation]
  refine le_trans (_root_.tsum_le_tsum fun K => ?_) (_root_.tsum_comp_le_tsum_of_injective
    (Subtype.val_injective (p := fun K : Fin n → Mode d => ∃ j, M < ‖momentum L (K j)‖)) _)
  obtain ⟨j, hj⟩ := K.2
  refine le_mul_of_one_le_left' ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    if M < ‖momentum L (K.1 j)‖ then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) (Finset.mem_univ j))
  simp [hj]

/-- `∑_{|p| > M} ⟪ψ, n_p ψ⟫ ≤ n ‖Q_M ψ‖²`. -/
theorem tail_le_highMass (ψ : sector d L n) (M : ℝ) :
    ∑' k : {k : Mode d // M < ‖momentum L k‖}, ENNReal.ofReal
      (⟪(lp.single 2 n ψ : Fock d L), occupation L (k : Mode d) (lp.single 2 n ψ)⟫_ℂ).re ≤
      n * highMass (ψ : L2 d L n) M := by
  classical
  rw [tsum_tail_occupation, highMass, ← ENNReal.tsum_mul_left]
  have h0 := tsum_subtype {K : Fin n → Mode d | ∃ j, M < ‖momentum L (K j)‖} (fun K =>
    (n : ℝ≥0∞) * ENNReal.ofReal (‖coeff (ψ : L2 d L n) K‖ ^ 2))
  refine le_trans (_root_.tsum_le_tsum fun K => ?_) h0.ge
  by_cases hK : ∃ j, M < ‖momentum L (K j)‖
  · rw [Set.indicator_of_mem (show K ∈ {K : Fin n → Mode d | ∃ j, M < ‖momentum L (K j)‖} from hK)]
    gcongr
    calc (∑ j, if M < ‖momentum L (K j)‖ then (1 : ℝ≥0∞) else 0) ≤ ∑ _j : Fin n, (1 : ℝ≥0∞) := by
          gcongr with j; split_ifs <;> simp
      _ = n := by simp
  · push Not at hK
    simp [fun j => not_lt.2 (hK j)]

/-- The tail of a pure state is comparable to the mass outside the cutoff. -/
theorem tail_of_isPure {Γ : DensityMatrix d L} {ψ : sector d L n} (h : IsPure Γ n ψ) (M : ℝ) :
    ENNReal.ofReal ((L ^ d)⁻¹) * highMass (ψ : L2 d L n) M ≤ Γ.tail M ∧
      Γ.tail M ≤ ENNReal.ofReal ((L ^ d)⁻¹) * (n * highMass (ψ : L2 d L n) M) := by
  have e : Γ.tail M = ENNReal.ofReal ((L ^ d)⁻¹) *
      ∑' k : {k : Mode d // M < ‖momentum L k‖}, ENNReal.ofReal
      (⟪(lp.single 2 n ψ : Fock d L), occupation L (k : Mode d) (lp.single 2 n ψ)⟫_ℂ).re := by
    rw [DensityMatrix.tail]
    exact congrArg _ (tsum_congr fun k => by rw [N_of_isPure h])
  rw [e]
  exact ⟨by gcongr; exact highMass_le_tail ψ M, by gcongr; exact tail_le_highMass ψ M⟩

/-- The exponential moment of a pure state. -/
theorem M_of_isPure {Γ : DensityMatrix d L} {ψ : sector d L n} (h : IsPure Γ n ψ) (a : ℝ) :
    Γ.M a = ENNReal.ofReal ((L ^ d)⁻¹) * expNormSq a (ψ : L2 d L n) := by
  rw [DensityMatrix.M, ← B.tsum_exp_inner_occupation]
  exact congrArg _ (tsum_congr fun k => by rw [N_of_isPure h])

end NYMomentum.H

end
