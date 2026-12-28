module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import NYMomentum.Lib.G.TimeAverage
public import NYMomentum.Lib.G.TwoParticle
public import NYMomentum.Support.SectorClosed

/-!
# Exponential moments along the evolution (tex 780-800)

If the exponential norm of `e^{-itA} ψ` is square integrable over an interval of positive length,
where `A` is the energy operator of `n ≥ 2` particles, then `ψ = 0`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The Fourier coefficient as a bounded functional on the sector. -/
@[expose] noncomputable def coeffCLM (K : Fin n → Mode d) : sector d L n →L[ℂ] ℂ :=
  (innerSL ℂ (C.planeBasis d L n K)) ∘L (sector d L n).subtypeL

theorem coeffCLM_apply (K : Fin n → Mode d) (ψ : sector d L n) :
    coeffCLM K ψ = coeff (ψ : L2 d L n) K := C.inner_planeBasis _ K

/-- The exponential norm in terms of the extended norm of the Fourier coefficients. -/
theorem expNormSq_eq (a : ℝ) (ψ : L2 d L n) :
    expNormSq a ψ = ∑' K, ENNReal.ofReal (∑ j, Real.exp (a * ‖momentum L (K j)‖)) *
      ‖coeff ψ K‖ₑ ^ (2 : ℝ) := by
  refine tsum_congr fun K => ?_
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le), ENNReal.rpow_two,
    ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The Cauchy-Schwarz inequality in time for the exponential norm (tex 784-788). -/
theorem expNormSq_average_le (a : ℝ) {φ : ℝ → sector d L n} (hφ : Continuous φ) {η : ℝ → ℝ}
    (hη : Continuous η) (hc : HasCompactSupport η) {S : Set ℝ} (hS : MeasurableSet S)
    (hsupp : ∀ t ∉ S, η t = 0) :
    expNormSq a ((∫ t, η t • φ t : sector d L n) : L2 d L n) ≤
      (∫⁻ t, ‖η t‖ₑ ^ (2 : ℝ)) * ∫⁻ t in S, expNormSq a (φ t : L2 d L n) := by
  have hi : Integrable fun t => η t • φ t :=
    (hη.smul hφ).integrable_of_hasCompactSupport hc.smul_right
  have hcK : ∀ K, Continuous fun t => coeff (φ t : L2 d L n) K := fun K => 
    ((coeffCLM (L := L) K).continuous.comp hφ).congr fun t => coeffCLM_apply K (φ t)
  have hm : ∀ K, Measurable fun t => ‖coeff (φ t : L2 d L n) K‖ₑ := fun K =>
    (hcK K).eNorm.measurable
  have h1 : ∀ K, ‖coeff ((∫ t, η t • φ t : sector d L n) : L2 d L n) K‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ t, ‖η t‖ₑ ^ (2 : ℝ)) * ∫⁻ t in S, ‖coeff (φ t : L2 d L n) K‖ₑ ^ (2 : ℝ) := by
    intro K
    have h2 : coeff ((∫ t, η t • φ t : sector d L n) : L2 d L n) K =
        ∫ t, η t • coeff (φ t : L2 d L n) K := by
      rw [← coeffCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hi]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      change coeffCLM K (η t • φ t) = η t • coeff (φ t : L2 d L n) K
      rw [← coeffCLM_apply]
      exact (coeffCLM K).map_smul_of_tower (η t) (φ t)
    have h3 : ‖∫ t, η t • coeff (φ t : L2 d L n) K‖ₑ ≤
        ∫⁻ t, ‖η t‖ₑ * S.indicator (fun t => ‖coeff (φ t : L2 d L n) K‖ₑ) t := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
      by_cases ht : t ∈ S
      · rw [Set.indicator_of_mem ht, eNorm_smul]
      · rw [hsupp t ht, zero_smul]; simp
    have h4 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure ℝ) Real.HolderConjugate.two_two
      (f := fun t => ‖η t‖ₑ) (g := S.indicator fun t => ‖coeff (φ t : L2 d L n) K‖ₑ)
      hη.eNorm.measurable.aemeasurable ((hm K).indicator hS).aemeasurable
    have h5 : ∫⁻ t, (S.indicator (fun t => ‖coeff (φ t : L2 d L n) K‖ₑ) t) ^ (2 : ℝ) =
        ∫⁻ t in S, ‖coeff (φ t : L2 d L n) K‖ₑ ^ (2 : ℝ) := by
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ S <;> simp [ht]
    rw [h2]
    refine (ENNReal.rpow_le_rpow (h3.trans h4) zero_le_two).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, h5]
    norm_num
  rw [expNormSq_eq]
  simp only [expNormSq_eq]
  rw [lintegral_tsum fun K => (((hm K).pow_const _).const_mul _).aemeasurable,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun K => ?_
  rw [lintegral_const_mul _ ((hm K).pow_const _), mul_left_comm]
  gcongr
  exact h1 K

/-- Representatives of scalar multiples. -/
theorem coe_smul_ae (c : ℂ) (v : sector d L n) {g : Config d L n → ℂ}
    (h : ((v : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] g) :
    (((c • v : sector d L n) : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] c • g := by
  filter_upwards [Lp.coeFn_smul c (v : L2 d L n), h] with X h1 h2
  rw [Submodule.coe_smul, h1, Pi.smul_apply, Pi.smul_apply, h2]

/-- **No evolution with an integrable exponential moment**, for a second-order symbol with constant
coefficients and `n ≥ 2` particles. -/
theorem eq_zero_of_lintegral_expNormSq (W : Interaction d R) (hW : Standing W L) (hn : 2 ≤ n)
    (b c : ℝ) (α : Space d) {s : ℝ} (hs : s ≠ 0) {mK : (Fin n → Mode d) → ℝ}
    (hm : ∀ K, mK K = b * (∑ j, ‖momentum L (K j)‖ ^ 2) + (∑ j, ⟪α, momentum L (K j)⟫_ℝ) + c)
    (hA : IsSelfAdjoint (energyGraph W L n mK s).toLinearPMap) (ψ : sector d L n) {a : ℝ}
    (ha : 0 < a) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (h : ∫⁻ t in Set.Icc t₀ t₁, expNormSq a (flow hA t ψ : L2 d L n) ≠ ∞) : ψ = 0 := by
  refine eq_zero_of_averages hA ψ ht fun η hη hc hsupp => ?_
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  have hη' : Continuous (deriv η) := hη1.continuous_deriv le_rfl
  have hout : ∀ t ∉ Set.Icc t₀ t₁, t ∉ tsupport η := fun t ht' h' =>
    ht' (Set.Ioo_subset_Icc_self (hsupp h'))
  have hfin : ∀ θ : ℝ → ℝ, Continuous θ → HasCompactSupport θ →
      (∀ t ∉ Set.Icc t₀ t₁, θ t = 0) →
      expNormSq a ((∫ t, θ t • flow hA t ψ : sector d L n) : L2 d L n) ≠ ∞ := by
    intro θ hθ hθc hθ0
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ h)
      (expNormSq_average_le a (continuous_flow hA ψ) hθ hθc measurableSet_Icc hθ0)
    have h1 : MemLp θ 2 volume := hθ.memLp_of_hasCompactSupport hθc
    have h2 := (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      h1.eLpNorm_lt_top).ne
    simpa using h2
  obtain ⟨f, hf, huf⟩ := exists_isAnalytic_of_expNormSq (by omega) ha
    (hfin η hη.continuous hc fun t ht' => image_eq_zero_of_notMem_tsupport (hout t ht'))
  obtain ⟨g, hg, hvg⟩ := exists_isAnalytic_of_expNormSq (by omega) ha
    (hfin (deriv η) hη' hc.deriv fun t ht' => image_eq_zero_of_notMem_tsupport
      fun h' => hout t ht' (tsupport_deriv_subset h'))
  have hgraph := average_mem_graph hA hη1 hc ψ
  rw [A.graph_energyGraph] at hgraph
  refine Subtype.ext (eq_zero_of_energyRel W hW hn b c α hs hm hgraph hf
    (an_const_smul hg (-Complex.I)) huf (coe_smul_ae (-Complex.I) _ hvg))

end NYMomentum.G

end
