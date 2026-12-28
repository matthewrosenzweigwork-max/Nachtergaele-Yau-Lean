module

public import NYMomentum.Lib.E.Duhamel
public import NYMomentum.Lib.E.Sectors

/-!
# The comparison for vectors of a sector

The commutator with the Hamiltonian is compared with the mollified form for vectors of arbitrary
norm, and the error is a quadratic form.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ} {m n : ℕ}

/-- The error density. -/
def eD (φ : Mollifier d) (η δ : ℝ) (p : Space d) : ℝ := 2 * δ + δ⁻¹ * ‖1 - mh φ η p‖ ^ 2

/-- The error density is nonnegative. -/
theorem eD_nonneg (φ : Mollifier d) (η : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : Space d) :
    0 ≤ eD φ η δ p := by unfold eD; positivity

/-- The error density is bounded. -/
theorem eD_le (φ : Mollifier d) (η : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : Space d) :
    eD φ η δ p ≤ 2 * δ + δ⁻¹ * 4 := by
  have h1 : ‖1 - mh φ η p‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_mh_le φ η p
    rw [norm_one]; linarith
  have h2 : ‖1 - mh φ η p‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - mh φ η p)]
  unfold eD
  gcongr

/-- The error density is continuous. -/
theorem continuous_eD (φ : Mollifier d) (η δ : ℝ) : Continuous (eD φ η δ) :=
  continuous_const.add (continuous_const.mul ((continuous_const.sub (continuous_mh φ η)).norm.pow 2))

/-- The integral of `e` against the momentum measure of a vector. -/
def ev (e : Space d → ℝ) (v : Fock d L) : ℝ≥0∞ := ENNReal.ofReal ((L ^ d)⁻¹) *
  ∑' k : Mode d, ENNReal.ofReal (⟪v, occupation L k v⟫_ℂ).re * ENNReal.ofReal (e (momentum L k))

/-- Integrals against the momentum measure as sums. -/
theorem lintegral_momentumMeasure (Γ : DensityMatrix d L) {e : Space d → ℝ} (he : Continuous e) :
    ∫⁻ p, ENNReal.ofReal (e p) ∂Γ.momentumMeasure = ENNReal.ofReal ((L ^ d)⁻¹) *
      ∑' k : Mode d, ENNReal.ofReal (Γ.N k) * ENNReal.ofReal (e (momentum L k)) := by
  rw [DensityMatrix.momentumMeasure, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
  congr 1
  refine tsum_congr fun k => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ he.measurable.ennreal_ofReal, smul_eq_mul]

/-- `ev` is homogeneous. -/
theorem ev_smul (e : Space d → ℝ) (c : ℂ) (v : Fock d L) :
    ev e (c • v) = ENNReal.ofReal (‖c‖ ^ 2) * ev e v := by
  unfold ev
  rw [mul_left_comm, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal (‖c‖ ^ 2))]
  congr 1
  refine tsum_congr fun k => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (p := ‖c‖ ^ 2) (by positivity)]
  congr 2
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (conj c) c,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]

/-- The state of a pure density matrix. -/
theorem st_of_isPure {Γ : DensityMatrix d L} {ψ : sector d L n} (h : IsPure Γ n ψ) (X : Op d L) :
    st Γ X = ⟪(lp.single 2 n ψ : Fock d L), X (lp.single 2 n ψ)⟫_ℂ := by
  rw [st_apply, H.op_eq_rankOne h, InnerProductSpace.rankOne_comp, ContinuousLinearMap.trace_rankOne,
    ContinuousLinearMap.adjoint_inner_left]

/-- The momentum measure of a pure state is finite. -/
theorem isFiniteMeasure_of_isPure {Γ : DensityMatrix d L} {ψ : sector d L n} (h : IsPure Γ n ψ) :
    IsFiniteMeasure Γ.momentumMeasure := by
  refine ⟨?_⟩
  have h1 := lintegral_momentumMeasure Γ (e := fun _ => 1) continuous_const
  simp only [ENNReal.ofReal_one, mul_one, lintegral_const, one_mul] at h1
  rw [h1]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have h2 := H.tsum_tail_occupation ψ (-1)
  have h3 : ∀ k : Mode d, (-1 : ℝ) < ‖momentum L k‖ := fun k =>
    lt_of_lt_of_le (by norm_num) (norm_nonneg _)
  have h4 : ∑' k : Mode d, ENNReal.ofReal (Γ.N k) = ∑' k : {k : Mode d // -1 < ‖momentum L k‖},
      ENNReal.ofReal (⟪(lp.single 2 n ψ : Fock d L),
        occupation L (k : Mode d) (lp.single 2 n ψ)⟫_ℂ).re := by
    rw [← (Equiv.subtypeUnivEquiv h3).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [H.N_of_isPure h]
    rfl
  rw [h4, h2]
  have h5 : ∀ K : Fin n → Mode d, (∑ j, if (-1 : ℝ) < ‖momentum L (K j)‖ then (1 : ℝ≥0∞) else 0) *
      ENNReal.ofReal (‖coeff (ψ : L2 d L n) K‖ ^ 2) =
      (n : ℝ≥0∞) * ENNReal.ofReal (‖coeff (ψ : L2 d L n) K‖ ^ 2) := by
    intro K
    congr 1
    rw [Finset.sum_congr rfl fun j _ => ite_eq_left (h3 (K j))]
    simp
  rw [tsum_congr h5, ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top (by simp) ?_
  have h6 : Summable fun K : Fin n → Mode d => ‖coeff (ψ : L2 d L n) K‖ ^ 2 := by
    refine ((A.planeBasis d L n).hasSum_norm_inner_sq (ψ : L2 d L n)).summable.congr fun K => ?_
    rw [A.coeff_eq_inner]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun K => by positivity) h6]
  exact ENNReal.ofReal_lt_top

/-- The operator of the left side of (eq:weak). -/
def xOp (L : ℝ) [Fact (0 < L)] (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : CcSmooth d) (r : ℝ) : Op d L :=
  kOp L f₁ f₂ g₁ g₂ + (tOp L W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc r -
    (tOp L W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc r).adjoint)

/-- `commAvg` is homogeneous. -/
theorem commAvg_smul (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (c : ℂ) (ψ : sector d L (m + 2)) :
    commAvg W f₁ f₂ g₁ g₂ (c • ψ) = (conj c * c) * commAvg W f₁ f₂ g₁ g₂ ψ := by
  unfold commAvg
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h : commS W (tf L f₁ y) (tf L f₂ y) (c • ψ) = c • commS W (tf L f₁ y) (tf L f₂ y) ψ := by
    unfold commS
    simp only [map_smul, smul_sub]
  simp only [h, map_smul]
  have hl : ∀ u v : sector d L m, ⟪c • u, c • v⟫_ℂ = conj c * c * ⟪u, v⟫_ℂ := fun u v =>
    ((inner_smul_left u (c • v) c).trans (congrArg _ (inner_smul_right u v c))).trans
      (mul_assoc _ _ _).symm
  exact hl _ _

/-- `bF` is homogeneous. -/
theorem bF_smul (W : Interaction d R) (f₁ f₂ g₁ g₂ : CcSmooth d) (c : ℂ) (ψ : sector d L (m + 2)) :
    bF W f₁ f₂ g₁ g₂ (c • ψ) = (conj c * c) * bF W f₁ f₂ g₁ g₂ ψ := by
  have h : (lp.single 2 (m + 2) (c • ψ) : Fock d L) = c • lp.single 2 (m + 2) ψ :=
    map_smul (A.sectorIncl d L (m + 2)) c ψ
  rw [bF, bF, commAvg_smul, commAvg_smul, h, map_smul, inner_smul_left, inner_smul_right, map_mul,
    map_mul, Complex.conj_conj]
  ring

/-- **The comparison for vectors of a sector.** -/
theorem compare_vector (W : Interaction d R) (φ : Mollifier d) (f₁ f₂ g₁ g₂ : CcSmooth d) {r : ℝ}
    (hf : ∀ z : Space d, r ≤ ‖z‖ → f₁.toCc.1 z = 0 ∧ (W.mulAt z f₁.toCc).1 = 0 ∧
      (W.mulAt z f₂.toCc).1 = 0)
    (hg : ∀ z : Space d, r ≤ ‖z‖ → g₁.toCc.1 z = 0 ∧ (W.mulAt z g₁.toCc).1 = 0 ∧
      (W.mulAt z g₂.toCc).1 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : {η : ℝ // 0 < η}, ∃ L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], L₀ < L →
      ∀ (m : ℕ) (ψ : sector d L (m + 2)) (δ : ℝ), 0 < δ →
      ‖⟪(lp.single 2 (m + 2) ψ : Fock d L), xOp L W φ η f₁ f₂ g₁ g₂ r (lp.single 2 (m + 2) ψ)⟫_ℂ -
          bF W f₁ f₂ g₁ g₂ ψ‖ₑ ≤
        ENNReal.ofReal C * (ENNReal.ofReal δ * ENNReal.ofReal (‖ψ‖ ^ 2) +
          ev (eD φ η δ) (lp.single 2 (m + 2) ψ : Fock d L)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := compare_pure W φ f₁.toCc f₂.toCc g₁.toCc g₂.toCc
  obtain ⟨C₂, hC₂, h₂⟩ := compare_pure W φ g₁.toCc g₂.toCc f₁.toCc f₂.toCc
  refine ⟨C₁ + C₂, by positivity, fun η => ?_⟩
  obtain ⟨L₁, h₁⟩ := h₁ η
  obtain ⟨L₂, h₂⟩ := h₂ η
  refine ⟨max L₁ L₂, fun L _ hL m ψ δ hδ => ?_⟩
  -- the case of a unit vector
  have unit : ∀ u : sector d L (m + 2), ‖u‖ = 1 →
      ‖⟪(lp.single 2 (m + 2) u : Fock d L), xOp L W φ η f₁ f₂ g₁ g₂ r (lp.single 2 (m + 2) u)⟫_ℂ -
          bF W f₁ f₂ g₁ g₂ u‖ₑ ≤
        ENNReal.ofReal (C₁ + C₂) * (ENNReal.ofReal δ +
          ev (eD φ η δ) (lp.single 2 (m + 2) u : Fock d L)) := by
    intro u hu
    obtain ⟨Γ, hΓ⟩ := H.exists_isPure u hu
    have hfin := isFiniteMeasure_of_isPure hΓ
    have hst := st_of_isPure hΓ
    have a1 := h₁ L ((le_max_left _ _).trans_lt hL) m u Γ hst δ hδ
    have a2 := h₂ L ((le_max_right _ _).trans_lt hL) m u Γ hst δ hδ
    set E : ℝ := δ + δ * (2 * Γ.momentumMeasure.real Set.univ) +
      δ⁻¹ * ∫ p, ‖1 - mh φ η p‖ ^ 2 ∂Γ.momentumMeasure
    have hE : ENNReal.ofReal E = ENNReal.ofReal δ +
        ev (eD φ η δ) (lp.single 2 (m + 2) u : Fock d L) := by
      have i0 : Integrable (eD φ η δ) Γ.momentumMeasure :=
        Integrable.of_bound (continuous_eD φ η δ).aestronglyMeasurable (2 * δ + δ⁻¹ * 4)
          (ae_of_all _ fun p => by
            rw [Real.norm_of_nonneg (eD_nonneg φ η hδ p)]; exact eD_le φ η hδ p)
      have i1 : Integrable (fun p => ‖1 - mh φ η p‖ ^ 2) Γ.momentumMeasure := by
        refine Integrable.of_bound
          ((continuous_const.sub (continuous_mh φ η)).norm.pow 2).aestronglyMeasurable 4
          (ae_of_all _ fun p => ?_)
        have h1 : ‖1 - mh φ η p‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          have := norm_mh_le φ η p
          rw [norm_one]; linarith
        rw [Real.norm_of_nonneg (by positivity)]
        nlinarith [norm_nonneg (1 - mh φ η p)]
      have e1 : E = δ + ∫ p, eD φ η δ p ∂Γ.momentumMeasure := by
        unfold eD
        rw [integral_add (integrable_const _) (i1.const_mul _), integral_const,
          integral_const_mul, smul_eq_mul]
        simp only [E]
        ring
      have e2 : ev (eD φ η δ) (lp.single 2 (m + 2) u : Fock d L) =
          ∫⁻ p, ENNReal.ofReal (eD φ η δ p) ∂Γ.momentumMeasure := by
        rw [lintegral_momentumMeasure Γ (continuous_eD φ η δ), ev]
        simp only [H.N_of_isPure hΓ]
      rw [e1, ENNReal.ofReal_add hδ.le (integral_nonneg fun p => eD_nonneg φ η hδ p), e2,
        ofReal_integral_eq_lintegral_ofReal i0 (ae_of_all _ fun p => eD_nonneg φ η hδ p)]
    have e3 : ⟪(lp.single 2 (m + 2) u : Fock d L),
        xOp L W φ η f₁ f₂ g₁ g₂ r (lp.single 2 (m + 2) u)⟫_ℂ - bF W f₁ f₂ g₁ g₂ u =
        -(commAvg W f₁.toCc f₂.toCc g₁.toCc g₂.toCc u -
          (pairTerm Γ.avgWord W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc +
            thirdTerm Γ.avgWord W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc)) +
        conj (commAvg W g₁.toCc g₂.toCc f₁.toCc f₂.toCc u -
          (pairTerm Γ.avgWord W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc +
            thirdTerm Γ.avgWord W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc)) := by
      rw [← hst, xOp, map_add, map_sub, st_adjoint, st_tOp Γ W φ η _ _ hf, st_tOp Γ W φ η _ _ hg,
        hst, bF, map_sub]
      ring
    rw [e3, ← hE, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, RCLike.norm_conj, add_mul]
    exact add_le_add a1 a2
  by_cases h0 : ψ = 0
  · obtain ⟨-, K, -, hK⟩ := bF_form W f₁ f₂ g₁ g₂ L m
    have h1 : bF W f₁ f₂ g₁ g₂ ψ = 0 := by
      have := hK ψ
      rw [h0, norm_zero] at this
      rw [h0]
      exact norm_le_zero_iff.1 (this.trans (by simp))
    have h2 : (lp.single 2 (m + 2) ψ : Fock d L) = 0 := by
      rw [h0]; exact map_zero (A.sectorIncl d L (m + 2))
    rw [h1, h2, inner_zero_left, sub_zero, eNorm_zero]
    exact zero_le
  · have hn : 0 < ‖ψ‖ := norm_pos_iff.2 h0
    set c : ℂ := (‖ψ‖ : ℂ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
    have hcn : ‖c‖ = ‖ψ‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hn.le]
    set u : sector d L (m + 2) := c⁻¹ • ψ
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, hcn, inv_mul_cancel₀ hn.ne']
    have hψ : ψ = c • u := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hs : (lp.single 2 (m + 2) ψ : Fock d L) = c • lp.single 2 (m + 2) u := by
      conv_lhs => rw [hψ]
      exact map_smul (A.sectorIncl d L (m + 2)) c u
    have h3 : bF W f₁ f₂ g₁ g₂ ψ = (conj c * c) * bF W f₁ f₂ g₁ g₂ u := by
      conv_lhs => rw [hψ]
      exact bF_smul W f₁ f₂ g₁ g₂ c u
    rw [hs, h3, ev_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← mul_sub,
      eNorm_mul, hcn]
    have h4 : ‖conj c * c‖ₑ = ENNReal.ofReal (‖ψ‖ ^ 2) := by
      rw [← ofReal_norm, norm_mul, RCLike.norm_conj, hcn, sq]
    rw [h4]
    refine (mul_le_mul_right (unit u hu) _).trans (le_of_eq ?_)
    ring

end NYMomentum.E

end
