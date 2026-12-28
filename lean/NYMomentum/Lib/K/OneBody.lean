module

public import NYMomentum.Lib.K.Deriv
public import NYMomentum.Lib.K.EigenTest
public import NYMomentum.Lib.K.PairCount
public import NYMomentum.Lib.K.Weight

/-!
# The one-body freezing error

(2264-2292): in the one-body form of a boxed test function near `y` the multipliers are replaced by
their values at `y`. The error is bounded by their local oscillation and by the kinetic energy in a
ball around `y`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs : ℝ}

/-- The indicator of the ball of radius `ρ` around `y`. -/
def ib (L : ℝ) [Fact (0 < L)] (ρ : ℝ) (y x : Torus d L) : ℝ := ind d L ρ (x - y)

theorem ib_nonneg (ρ : ℝ) (y x : Torus d L) : 0 ≤ ib L ρ y x := ind_nonneg _ _

theorem ib_le_one (ρ : ℝ) (y x : Torus d L) : ib L ρ y x ≤ 1 := ind_le_one _ _

theorem ib_mul_self (ρ : ℝ) (y x : Torus d L) : ib L ρ y x * ib L ρ y x = ib L ρ y x := by
  rcases le_or_gt ‖rep (x - y)‖ ρ with h | h
  · rw [ib, ind_of_le h, one_mul]
  · rw [ib, ind_of_lt h, zero_mul]

theorem bw_ib (ρ : ℝ) (y : Torus d L) : BW (ib L ρ y) :=
  ⟨(measurable_ind ρ).comp (measurable_id.sub_const y), 1, fun x => by
    rw [abs_of_nonneg (ib_nonneg ρ y x)]; exact ib_le_one ρ y x⟩

omit [Fact (0 < L)] in
theorem BW.mul {b c : Torus d L → ℝ} (hb : BW b) (hc : BW c) : BW fun x => b x * c x := by
  obtain ⟨B, hB⟩ := hb.2
  obtain ⟨C, hC⟩ := hc.2
  refine ⟨hb.1.mul hc.1, B * C, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hB x) (hC x) (abs_nonneg _) ((abs_nonneg _).trans (hB x))

omit [Fact (0 < L)] in
theorem BW.sub_const {b : Torus d L → ℝ} (hb : BW b) (c : ℝ) : BW fun x => b x - c := by
  obtain ⟨B, hB⟩ := hb.2
  exact ⟨hb.1.sub_const c, B + |c|, fun x => (abs_sub _ _).trans (by linarith [hB x])⟩

/-- Products of weights act one after the other. -/
theorem mulOp_at0_mul {b c : Torus d L → ℝ} (hb : BW b) (hc : BW c) (ψ : L2 d L (n + 1)) :
    C.mulOp (K.at0 fun x => b x * c x) ψ = C.mulOp (K.at0 b) (C.mulOp (K.at0 c) ψ) := by
  refine Lp.ext ?_
  filter_upwards [C.coeFn_mulOp (hb.mul hc).at0 ψ, C.coeFn_mulOp hb.at0 (C.mulOp (K.at0 c) ψ),
    C.coeFn_mulOp hc.at0 ψ] with X h1 h2 h3
  rw [h1, h2, h3]
  simp only [K.at0]
  push_cast
  ring

/-- Splitting off a constant. -/
theorem mulOp_at0_sub {b : Torus d L → ℝ} (hb : BW b) (c : ℝ) (ψ : L2 d L (n + 1)) :
    C.mulOp (K.at0 b) ψ = (c : ℂ) • ψ + C.mulOp (K.at0 fun x => b x - c) ψ := by
  refine Lp.ext ?_
  filter_upwards [C.coeFn_mulOp hb.at0 ψ, C.coeFn_mulOp (hb.sub_const c).at0 ψ,
    Lp.coeFn_add ((c : ℂ) • ψ) (C.mulOp (K.at0 fun x => b x - c) ψ), Lp.coeFn_smul (c : ℂ) ψ]
    with X h1 h2 h3 h4
  rw [h1, h3, Pi.add_apply, h4, h2, Pi.smul_apply, smul_eq_mul]
  simp only [K.at0]
  push_cast
  ring

/-- Boxed functions, pointwise. -/
theorem tf_ae (g : Cc d) (y : Torus d L) :
    (tf L g y : Torus d L → ℂ) =ᵐ[volume] fun x => g.1 (rep (x - y)) := by
  rw [tf, ← toLp_box]
  exact (g.memLp_box L y).coeFn_toLp

/-- Boxed functions are supported in a ball. -/
theorem mulOp_ib_tf {g : Cc d} {ρ : ℝ} (hg : ∀ x, ρ < ‖x‖ → g.1 x = 0) (y : Torus d L) :
    C.mulOp (K.at0 (ib L ρ y)) (vone (tf L g y)) = vone (tf L g y) := by
  refine Lp.ext ?_
  filter_upwards [C.coeFn_mulOp (bw_ib ρ y).at0 (vone (tf L g y)), vone_ae (tf L g y),
    measurePreserving_eval0.quasiMeasurePreserving.ae (tf_ae g y)] with X h1 h2 h3
  rw [h1, h2, h3, K.at0, ib]
  rcases le_or_gt ‖rep (X 0 - y)‖ ρ with h | h
  · rw [ind_of_le h, Complex.ofReal_one, one_mul]
  · rw [hg _ h, mul_zero]

/-- The norm of a weighted boxed function. -/
theorem norm_sq_mulOp_tf {g : Cc d} {F : ℝ} (hF : ∀ x, ‖g.1 x‖ ≤ F) {b : Torus d L → ℝ}
    (hb : BW b) (y : Torus d L) :
    ‖C.mulOp (K.at0 b) (vone (tf L g y))‖ ^ 2 ≤ F ^ 2 * ∫ x, b x ^ 2 := by
  have h1 : ‖C.mulOp (K.at0 b) (vone (tf L g y))‖ ^ 2 = ∫ x, b x ^ 2 * ‖g.1 (rep (x - y))‖ ^ 2 := by
    have h2 := @inner_self_eq_norm_sq ℂ _ _ _ _ (C.mulOp (K.at0 b) (vone (tf L g y)))
    rw [← h2, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _),
      ← measurePreserving_eval0.integral_comp' (f := (MeasurableEquiv.funUnique (Fin 1) (Torus d L)))]
    refine integral_congr_ae ?_
    filter_upwards [C.coeFn_mulOp hb.at0 (vone (tf L g y)), vone_ae (tf L g y),
      measurePreserving_eval0.quasiMeasurePreserving.ae (tf_ae g y)] with X h3 h4 h5
    rw [@inner_self_eq_norm_sq ℂ, h3, h4, h5, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    rfl
  rw [h1, ← integral_const_mul]
  obtain ⟨B, hB⟩ := hb.2
  have hi : Integrable fun x => b x ^ 2 := integrable_of_bdd (hb.1.pow_const 2) (C := B ^ 2)
    fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (hi.const_mul _)
    (ae_of_all _ fun x => ?_)
  simp only
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF _) 2) (sq_nonneg _)

/-- The norm of a localized vector. -/
theorem nw_ib (ρ : ℝ) (y : Torus d L) (φ : L2 d L (n + 1)) :
    nw (ib L ρ y) φ = ((n : ℝ) + 1) * ‖C.mulOp (K.at0 (ib L ρ y)) φ‖ ^ 2 := by
  rw [nw_eq_inner (bw_ib ρ y)]
  congr 1
  have e : C.mulOp (K.at0 (ib L ρ y)) φ =
      C.mulOp (K.at0 (ib L ρ y)) (C.mulOp (K.at0 (ib L ρ y)) φ) := by
    rw [← mulOp_at0_mul (bw_ib ρ y) (bw_ib ρ y)]
    congr 2
    funext X
    exact (ib_mul_self ρ y (X 0)).symm
  rw [e, ← C.inner_mulOp_symm, ← RCLike.re_eq_complex_re, @inner_self_eq_norm_sq ℂ, ← e]

/-- **One term of the one-body freezing error.** -/
theorem norm_inner_err_le {g : Cc d} {F ρ : ℝ} (hF : ∀ x, ‖g.1 x‖ ≤ F)
    (hg : ∀ x, ρ < ‖x‖ → g.1 x = 0) {b : Torus d L → ℝ} (hb : BW b) (y : Torus d L)
    (χ : L2 d L n) (φ : L2 d L (n + 1)) {δ : ℝ} (hδ : 0 < δ) :
    ‖⟪vone (tf L g y), C.mulOp (K.at0 b) (hh χ φ)⟫_ℂ‖ ≤
      F / 2 * (δ⁻¹ * (∫ x, ib L ρ y x * b x ^ 2) * ‖χ‖ ^ 2 + δ * nw (ib L ρ y) φ) := by
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  have hI := bw_ib (L := L) ρ y
  set u := C.mulOp (K.at0 fun x => b x * ib L ρ y x) (vone (tf L g y)) with hu
  set v := C.mulOp (K.at0 (ib L ρ y)) φ with hv
  have e1 : ⟪vone (tf L g y), C.mulOp (K.at0 b) (hh χ φ)⟫_ℂ = ⟪u, hh χ v⟫_ℂ := by
    rw [hu, mulOp_at0_mul hb hI, mulOp_ib_tf hg, hv, ← mulOp_hh hI, ← C.inner_mulOp_symm,
      ← C.inner_mulOp_symm (a := K.at0 (ib L ρ y)), ← mulOp_at0_mul hI hb]
    have e2 : (K.at0 fun x => ib L ρ y x * b x : Config d L (0 + 1) → ℝ) =
        K.at0 fun x => b x * ib L ρ y x := by
      funext X; exact mul_comm _ _
    rw [e2, mulOp_at0_mul hb hI, mulOp_ib_tf hg]
  have h1 : ‖u‖ ^ 2 ≤ F ^ 2 * ∫ x, ib L ρ y x * b x ^ 2 := by
    refine (norm_sq_mulOp_tf hF (hb.mul hI) y).trans (le_of_eq ?_)
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [mul_pow, sq (ib L ρ y x), ib_mul_self, mul_comm]
  set Q := ∫ x, ib L ρ y x * b x ^ 2 with hQ
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => mul_nonneg (ib_nonneg _ _ _) (sq_nonneg _)
  have h2 : ‖u‖ ≤ F * √Q := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hQ0]; exact h1
  have h3 := norm_hh_le χ v
  rw [e1]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul h2 h3 (norm_nonneg _) (by positivity)).trans ?_)
  have h4 : nw (ib L ρ y) φ = (√((n : ℝ) + 1) * ‖v‖) ^ 2 := by
    rw [nw_ib, mul_pow, Real.sq_sqrt (by positivity)]
  rw [h4]
  have h5 : δ⁻¹ * Q * ‖χ‖ ^ 2 = δ⁻¹ * (√Q * ‖χ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hQ0]; ring
  rw [h5]
  set p := √Q * ‖χ‖
  set q := √((n : ℝ) + 1) * ‖v‖
  have h6 : 2 * (p * q) ≤ δ⁻¹ * p ^ 2 + δ * q ^ 2 := by
    have h7 : 0 ≤ δ⁻¹ * (p - δ * q) ^ 2 := by positivity
    have h8 : δ⁻¹ * (p - δ * q) ^ 2 = δ⁻¹ * p ^ 2 + δ * q ^ 2 - 2 * (p * q) := by
      field_simp
      ring
    linarith
  have h9 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ F / 2)
  calc F * √Q * (√((n : ℝ) + 1) * (‖χ‖ * ‖v‖)) = F / 2 * (2 * (p * q)) := by ring
    _ ≤ _ := h9

/-- The multipliers are bounded everywhere. -/
def PB (m : Multipliers d L βs) (C₀ : ℝ) : Prop :=
  ∀ x, |m.ζ x| ≤ C₀ ∧ ‖m.ξ x‖ ≤ C₀ ∧ |m.β x| ≤ C₀

theorem PB.bwβ {m : Multipliers d L βs} {C₀ : ℝ} (h : PB m C₀) : BW m.β :=
  ⟨m.meas.2.2, C₀, fun x => (h x).2.2⟩

theorem PB.bwζ {m : Multipliers d L βs} {C₀ : ℝ} (h : PB m C₀) : BW m.ζ :=
  ⟨m.meas.1, C₀, fun x => (h x).1⟩

theorem PB.bwξ {m : Multipliers d L βs} {C₀ : ℝ} (h : PB m C₀) (i : Fin d) :
    BW fun x => (m.ξ x).ofLp i :=
  ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp m.meas.2.1, C₀, fun x =>
    (PiLp.norm_apply_le (m.ξ x) i).trans (h x).2.1⟩

/-- The oscillation of the multipliers. -/
def dd (m : Multipliers d L βs) (y x : Torus d L) : ℝ :=
  |m.β x - m.β y| + ‖m.ξ x - m.ξ y‖ + |m.ζ x - m.ζ y|

/-- The one-body freezing error. -/
def oErr (m : Multipliers d L βs) (f : CcSmooth d) (y : Torus d L) (χ : L2 d L n)
    (ψ : L2 d L (n + 1)) (D : Fin (n + 1) → Fin d → L2 d L (n + 1)) : ℂ :=
  (1 / 2 : ℂ) * ∑ i, ⟪tD L f y 0 i, C.mulOp (K.at0 fun x => m.β x - m.β y) (hh χ (D 0 i))⟫_ℂ
    - (1 / 2 : ℂ) * ∑ i, (⟪vone (tf L f.toCc y),
        C.mulOp (K.at0 fun x => (m.ξ x).ofLp i - (m.ξ y).ofLp i) (hh χ (D 0 i))⟫_ℂ +
      ⟪tD L f y 0 i, C.mulOp (K.at0 fun x => (m.ξ x).ofLp i - (m.ξ y).ofLp i) (hh χ ψ)⟫_ℂ)
    - ⟪vone (tf L f.toCc y), C.mulOp (K.at0 fun x => m.ζ x - m.ζ y) (hh χ ψ)⟫_ℂ

/-- **Freezing the multipliers in the one-body form** (2264-2292). -/
theorem oF_eq {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) (f : CcSmooth d)
    (hf : Function.support f.toCc.1 ⊆ cube d L) (hl : Function.support f.lap.1 ⊆ cube d L)
    (hf' : ∀ i, Function.support (dCc f i).1 ⊆ cube d L) (y : Torus d L) (χ : L2 d L n)
    {ψ : L2 d L (n + 1)} {D : Fin (n + 1) → Fin d → L2 d L (n + 1)} (hD : IsMomentum ψ D) :
    oF m (tf L f.toCc y) (tD L f y) χ ψ D =
      (m.β y : ℂ) * ⟪vone ((-(1 / 2) : ℂ) • tf L f.lap y), hh χ ψ⟫_ℂ
      - ∑ i, ((m.ξ y).ofLp i : ℂ) * ⟪tD L f y 0 i, hh χ ψ⟫_ℂ
      - (m.ζ y : ℂ) * ⟪vone (tf L f.toCc y), hh χ ψ⟫_ℂ + oErr m f y χ ψ D := by
  have hM := isMomentum_tf f hf hf' y
  have hH := isMomentum_hh χ hD
  have eB : (C.symB m 0 : Config d L 1 → ℝ) = K.at0 m.β := rfl
  have eX : ∀ i, (C.symX m 0 i : Config d L 1 → ℝ) = K.at0 fun x => (m.ξ x).ofLp i := fun i => rfl
  have eZ : (C.symZ m 0 : Config d L 1 → ℝ) = K.at0 m.ζ := rfl
  rw [oF, C.localForm_eq, inner_symV_free, add_zero]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, eB, eX, eZ]
  have e1 : ∀ i, ⟪tD L f y 0 i, C.mulOp (K.at0 m.β) (hh χ (D 0 i))⟫_ℂ =
      (m.β y : ℂ) * ⟪tD L f y 0 i, hh χ (D 0 i)⟫_ℂ +
      ⟪tD L f y 0 i, C.mulOp (K.at0 fun x => m.β x - m.β y) (hh χ (D 0 i))⟫_ℂ := fun i => by
    rw [mulOp_at0_sub hm.bwβ (m.β y), inner_add_right, inner_smul_right]
  have e2 : ∀ i, ⟪vone (tf L f.toCc y), C.mulOp (K.at0 fun x => (m.ξ x).ofLp i) (hh χ (D 0 i))⟫_ℂ +
      ⟪tD L f y 0 i, C.mulOp (K.at0 fun x => (m.ξ x).ofLp i) (hh χ ψ)⟫_ℂ =
      2 * (((m.ξ y).ofLp i : ℂ) * ⟪tD L f y 0 i, hh χ ψ⟫_ℂ) +
      (⟪vone (tf L f.toCc y),
        C.mulOp (K.at0 fun x => (m.ξ x).ofLp i - (m.ξ y).ofLp i) (hh χ (D 0 i))⟫_ℂ +
      ⟪tD L f y 0 i, C.mulOp (K.at0 fun x => (m.ξ x).ofLp i - (m.ξ y).ofLp i) (hh χ ψ)⟫_ℂ) := by
    intro i
    rw [mulOp_at0_sub (hm.bwξ i) ((m.ξ y).ofLp i), mulOp_at0_sub (hm.bwξ i) ((m.ξ y).ofLp i) (hh χ ψ),
      inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_momentum_comm hM hH 0 i]
    ring
  have e3 := sum_inner_momentum (isKin_tf f hf hl y) hM hH
  rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e3,
    mulOp_at0_sub hm.bwζ (m.ζ y), inner_add_right, inner_smul_right, oErr]
  ring

theorem sum_affine {d : ℕ} (a P δ : ℝ) (t : Fin d → ℝ) :
    ∑ i, a * (P + δ * t i) = a * (d * P + δ * ∑ i, t i) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Bound of the one-body freezing error.** -/
theorem norm_oErr_le {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) (f : CcSmooth d) {F ρ : ℝ}
    (hF : ∀ x, ‖f.toCc.1 x‖ ≤ F ∧ ∀ i, ‖(dCc f i).1 x‖ ≤ F)
    (hρ : ∀ x, ρ < ‖x‖ → f.toCc.1 x = 0 ∧ ∀ i, (dCc f i).1 x = 0) (y : Torus d L)
    (χ : L2 d L n) (ψ : L2 d L (n + 1)) (D : Fin (n + 1) → Fin d → L2 d L (n + 1)) {δ : ℝ}
    (hδ : 0 < δ) :
    ‖oErr m f y χ ψ D‖ ≤ F * (d + 1) * (δ⁻¹ * (∫ x, ib L ρ y x * dd m y x ^ 2) * ‖χ‖ ^ 2 +
      δ * (nw (ib L ρ y) ψ + ∑ i, nw (ib L ρ y) (D 0 i))) := by
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0).1
  set Q := ∫ x, ib L ρ y x * dd m y x ^ 2 with hQ
  have hdd : Measurable (dd m y) := by
    unfold dd
    exact ((continuous_abs.measurable.comp (m.meas.2.2.sub_const _)).add
      (m.meas.2.1.sub_const _).norm).add (continuous_abs.measurable.comp (m.meas.1.sub_const _))
  have hdb : ∀ x, |dd m y x| ≤ 6 * C₀ := by
    intro x
    have h1 := hm x
    have h2 := hm y
    have h3 : |m.β x - m.β y| ≤ 2 * C₀ := (abs_sub _ _).trans (by linarith [h1.2.2, h2.2.2])
    have h4 : ‖m.ξ x - m.ξ y‖ ≤ 2 * C₀ := (norm_sub_le _ _).trans (by linarith [h1.2.1, h2.2.1])
    have h5 : |m.ζ x - m.ζ y| ≤ 2 * C₀ := (abs_sub _ _).trans (by linarith [h1.1, h2.1])
    rw [abs_of_nonneg (by unfold dd; positivity), dd]
    linarith
  have hQb : ∀ {b : Torus d L → ℝ}, BW b → (∀ x, |b x| ≤ dd m y x) →
      ∫ x, ib L ρ y x * b x ^ 2 ≤ Q := by
    intro b hb h
    have hsq : ∀ {c : Torus d L → ℝ}, BW c → Integrable fun x => ib L ρ y x * c x ^ 2 := by
      intro c hc
      have h1 := (bw_ib (L := L) ρ y).mul (hc.mul hc)
      refine (integrable_of_bdd h1.1 h1.2.choose_spec).congr (ae_of_all _ fun x => ?_)
      simp only
      ring
    refine integral_mono (hsq hb) (hsq ⟨hdd, _, hdb⟩) fun x => ?_
    refine mul_le_mul_of_nonneg_left ?_ (ib_nonneg _ _ _)
    rw [← sq_abs (b x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2
  have hnw : ∀ φ : L2 d L (n + 1), 0 ≤ nw (ib L ρ y) φ := fun φ => by rw [nw_ib]; positivity
  -- one term
  have key : ∀ {g : Cc d} (_ : ∀ x, ‖g.1 x‖ ≤ F) (_ : ∀ x, ρ < ‖x‖ → g.1 x = 0)
      {b : Torus d L → ℝ} (_ : BW b) (_ : ∀ x, |b x| ≤ dd m y x) (φ : L2 d L (n + 1)),
      ‖⟪vone (tf L g y), C.mulOp (K.at0 b) (hh χ φ)⟫_ℂ‖ ≤
        F / 2 * (δ⁻¹ * Q * ‖χ‖ ^ 2 + δ * nw (ib L ρ y) φ) := by
    intro g h1 h2 b hb h3 φ
    refine (norm_inner_err_le h1 h2 hb y χ φ hδ).trans ?_
    have := hQb hb h3
    gcongr
  have keyD : ∀ (i : Fin d) {b : Torus d L → ℝ} (_ : BW b) (_ : ∀ x, |b x| ≤ dd m y x)
      (φ : L2 d L (n + 1)), ‖⟪tD L f y 0 i, C.mulOp (K.at0 b) (hh χ φ)⟫_ℂ‖ ≤
        F / 2 * (δ⁻¹ * Q * ‖χ‖ ^ 2 + δ * nw (ib L ρ y) φ) := by
    intro i b hb h3 φ
    rw [tD, map_smul, inner_smul_left, norm_mul]
    have e : ‖conj (-Complex.I)‖ = 1 := by simp
    rw [e, one_mul]
    exact key (fun x => (hF x).2 i) (fun x hx => (hρ x hx).2 i) hb h3 φ
  have bβ : ∀ x, |m.β x - m.β y| ≤ dd m y x := fun x => by
    unfold dd; linarith [norm_nonneg (m.ξ x - m.ξ y), abs_nonneg (m.ζ x - m.ζ y)]
  have bζ : ∀ x, |m.ζ x - m.ζ y| ≤ dd m y x := fun x => by
    unfold dd; linarith [norm_nonneg (m.ξ x - m.ξ y), abs_nonneg (m.β x - m.β y)]
  have bξ : ∀ i x, |(m.ξ x).ofLp i - (m.ξ y).ofLp i| ≤ dd m y x := fun i x => by
    have h := PiLp.norm_apply_le (m.ξ x - m.ξ y) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h
    unfold dd; linarith [abs_nonneg (m.ζ x - m.ζ y), abs_nonneg (m.β x - m.β y)]
  set P := δ⁻¹ * Q * ‖χ‖ ^ 2 with hP
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => mul_nonneg (ib_nonneg _ _ _) (sq_nonneg _)
  have hP0 : 0 ≤ P := by positivity
  set N := nw (ib L ρ y) ψ
  set T := ∑ i, nw (ib L ρ y) (D 0 i)
  have hN : 0 ≤ N := hnw ψ
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => hnw _
  have s1 : ‖∑ i, ⟪tD L f y 0 i, C.mulOp (K.at0 fun x => m.β x - m.β y) (hh χ (D 0 i))⟫_ℂ‖ ≤
      F / 2 * (d * P + δ * T) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      keyD i (hm.bwβ.sub_const _) bβ (D 0 i)).trans (le_of_eq ?_))
    exact sum_affine _ _ _ _
  have s2 : ‖∑ i, (⟪vone (tf L f.toCc y),
        C.mulOp (K.at0 fun x => (m.ξ x).ofLp i - (m.ξ y).ofLp i) (hh χ (D 0 i))⟫_ℂ +
      ⟪tD L f y 0 i, C.mulOp (K.at0 fun x => (m.ξ x).ofLp i - (m.ξ y).ofLp i) (hh χ ψ)⟫_ℂ)‖ ≤
      F / 2 * (2 * d * P + δ * T + d * (δ * N)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans (add_le_add
      (key (fun x => (hF x).1) (fun x hx => (hρ x hx).1) ((hm.bwξ i).sub_const _) (bξ i) (D 0 i))
      (keyD i ((hm.bwξ i).sub_const _) (bξ i) ψ))).trans (le_of_eq ?_))
    rw [Finset.sum_add_distrib, sum_affine (F / 2) P δ fun i => nw (ib L ρ y) (D 0 i),
      sum_affine (F / 2) P δ fun _ => N, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have s3 := key (fun x => (hF x).1) (fun x hx => (hρ x hx).1) (hm.bwζ.sub_const (m.ζ y)) bζ ψ
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [oErr]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_mul, norm_mul, h12]
  have hfin : 1 / 2 * (F / 2 * (d * P + δ * T)) + 1 / 2 * (F / 2 * (2 * d * P + δ * T + d * (δ * N))) +
      F / 2 * (P + δ * N) ≤ F * (d + 1) * (P + δ * (N + T)) := by
    have k1 : 0 ≤ F * P := by positivity
    have k2 : 0 ≤ F * (δ * N) := by positivity
    have k3 : 0 ≤ F * (δ * T) := by positivity
    have k4 := mul_nonneg hd0 k1
    have k5 := mul_nonneg hd0 k2
    have k6 := mul_nonneg hd0 k3
    linarith
  linarith

end NYMomentum.K

end
