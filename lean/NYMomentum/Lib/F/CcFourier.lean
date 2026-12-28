module

public import NYMomentum.Defs.CcSmoothLap
public import NYMomentum.Defs.CcSmoothToCc
public import NYMomentum.Defs.MollifierAt
public import NYMomentum.Defs.InteractionMulAt
public import NYMomentum.Lib.F.Symbols
public import NYMomentum.Lib.Shared.LimitState
public import TauCeti.Analysis.Fourier.ChangeOfVariables
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Star
public import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Symbols of test functions

`ft f = 𝓕 f` and `fs f = conj (𝓕 f)` in `L²(dξ)` for `f ∈ C_c(ℝ^d)`, translations `tr x f`, continuity in the translation
and in the parameter of `W_z f`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate FourierTransform

@[expose] public noncomputable section

namespace NYMomentum.F

open Shared

variable {d : ℕ} {R : ℝ}

/-- `f_x(y) = f(y - x)` -/
def tr (x : Space d) (f : Cc d) : Cc d :=
  ⟨fun y => f.1 (y - x), f.2.1.comp (continuous_id.sub continuous_const),
    f.2.2.comp_homeomorph (Homeomorph.subRight x)⟩

/-- the translate of a smooth function -/
def trS (x : Space d) (f : CcSmooth d) : CcSmooth d :=
  ⟨fun y => f.1 (y - x), f.2.1.comp (contDiff_id.sub contDiff_const), (tr x f.toCc).2.2⟩

theorem toCc_trS (x : Space d) (f : CcSmooth d) : (trS x f).toCc = tr x f.toCc := rfl

theorem lap_trS (x : Space d) (f : CcSmooth d) : (trS x f).lap = tr x f.lap := by
  refine Subtype.ext (funext fun y => ?_)
  change Laplacian.laplacian (fun y => f.1 (y - x)) y = Laplacian.laplacian f.1 (y - x)
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  rw [iteratedFDeriv_comp_sub' 2 x]

theorem tr_zero (f : Cc d) : tr 0 f = f := Subtype.ext (funext fun y => by simp [tr])

theorem tr_tr (x y : Space d) (f : Cc d) : tr x (tr y f) = tr (x + y) f :=
  Subtype.ext (funext fun z => by simp only [tr, sub_sub])

/-- the `L¹` norm -/
def n1 (f : Cc d) : ℝ := ∫ x, ‖f.1 x‖

theorem n1_nonneg (f : Cc d) : 0 ≤ n1 f := integral_nonneg fun _ => norm_nonneg _

theorem integrable_cc (f : Cc d) : Integrable f.1 := f.2.1.integrable_of_hasCompactSupport f.2.2

theorem n1_tr (x : Space d) (f : Cc d) : n1 (tr x f) = n1 f :=
  integral_sub_right_eq_self (fun y => ‖f.1 y‖) x

theorem coeFn_ccLp (f : Cc d) : (ccLp f : Space d → ℂ) =ᵐ[volume] f.1 := MemLp.coeFn_toLp _

/-- `𝓕 f` in `L²` -/
def ft (f : Cc d) : Sym d := 𝓕 (ccLp f)

/-- `conj (𝓕 f)` in `L²` -/
def fs (f : Cc d) : Sym d := star (ft f)

theorem norm_ft (f : Cc d) : ‖ft f‖ = ‖ccLp f‖ := Lp.norm_fourier_eq _

theorem norm_fs (f : Cc d) : ‖fs f‖ = ‖ccLp f‖ := (norm_star _).trans (norm_ft f)

theorem coeFn_ft (f : Cc d) : (ft f : Space d → ℂ) =ᵐ[volume] 𝓕 f.1 :=
  (integrable_cc f).coeFn_fourier_toLp (f.2.1.memLp_of_hasCompactSupport f.2.2)

theorem coeFn_fs (f : Cc d) : (fs f : Space d → ℂ) =ᵐ[volume] fun ξ => conj (𝓕 f.1 ξ) := by
  filter_upwards [Lp.coeFn_star (ft f), coeFn_ft f] with ξ h1 h2
  rw [fs, h1, Pi.star_apply, h2]; rfl

theorem fourier_tr (x : Space d) (f : Cc d) (ξ : Space d) : 𝓕 (tr x f).1 ξ = chr (-x) ξ * 𝓕 f.1 ξ := by
  have h := TauCeti.fourier_comp_sub_const f.1 x ξ
  refine h.trans ?_
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, chr, inner_neg_right, real_inner_comm]
  congr 2
  push_cast; ring

theorem norm_fourier_le (f : Cc d) (ξ : Space d) : ‖𝓕 f.1 ξ‖ ≤ n1 f := Real.norm_fourier_le_integral_norm f.1 ξ

theorem ae_norm_fs_le (f : Cc d) : ∀ᵐ ξ, ‖fs f ξ‖ ≤ n1 f := by
  filter_upwards [coeFn_fs f] with ξ h
  rw [h, RCLike.norm_conj]; exact norm_fourier_le f ξ

theorem ae_norm_ft_le (f : Cc d) : ∀ᵐ ξ, ‖ft f ξ‖ ≤ n1 f := by
  filter_upwards [coeFn_ft f] with ξ h
  rw [h]; exact norm_fourier_le f ξ

/-- the projection onto `|ξ| ≤ N` -/
def PN (N : ℝ) (u : Sym d) : Sym d := cut N u 1

theorem coeFn_PN (N : ℝ) (u : Sym d) : (PN N u : Space d → ℂ) =ᵐ[volume] (KB d N).indicator u := by
  filter_upwards [coeFn_cut N u 1] with ξ h
  rw [PN, h]
  by_cases hξ : ξ ∈ KB d N
  · rw [extK_of_mem _ hξ, Set.indicator_of_mem hξ]; simp
  · rw [extK_of_notMem _ hξ, Set.indicator_of_notMem hξ, zero_mul]

theorem norm_PN_le (N : ℝ) (u : Sym d) : ‖PN N u‖ ≤ ‖u‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_PN N u] with ξ h
  rw [h]; exact norm_indicator_le_norm_self _ _

theorem star_PN (N : ℝ) (u : Sym d) : star (PN N u) = PN N (star u) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (PN N u), coeFn_PN N u, coeFn_PN N (star u), Lp.coeFn_star u] with ξ h1 h2 h3 h4
  rw [h1, Pi.star_apply, h2, h3]
  by_cases hξ : ξ ∈ KB d N
  · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, h4, Pi.star_apply]
  · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, star_zero]

/-- translation of the test function is multiplication of the symbol by a character, annihilation operators -/
theorem cut_fs (N : ℝ) (x : Space d) (f : Cc d) : cut N (fs f) (EN N (realPt x)) = PN N (fs (tr x f)) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cut N (fs f) (EN N (realPt x)), coeFn_PN N (fs (tr x f)), coeFn_fs f, coeFn_fs (tr x f)]
    with ξ h1 h2 h3 h4
  rw [h1, h2, extK_EN_realPt]
  by_cases hξ : ξ ∈ KB d N
  · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, h3, h4, fourier_tr, map_mul, conj_chr, neg_neg]
  · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, zero_mul]

/-- the same for creation operators -/
theorem cut_ft (N : ℝ) (x : Space d) (f : Cc d) : cut N (ft f) (EN N (realPt (-x))) = PN N (ft (tr x f)) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cut N (ft f) (EN N (realPt (-x))), coeFn_PN N (ft (tr x f)), coeFn_ft f, coeFn_ft (tr x f)]
    with ξ h1 h2 h3 h4
  rw [h1, h2, extK_EN_realPt]
  by_cases hξ : ξ ∈ KB d N
  · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, h3, h4, fourier_tr]
  · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, zero_mul]

theorem cut_wave (N : ℝ) (x y : Space d) : cut N (wave N y) (EN N (realPt x)) = wave N (x + y) := by
  rw [wave, cut_cut, ← EN_add, wave, NYMomentum.D.realPt_add, add_comm]

theorem star_wave (N : ℝ) (x : Space d) : star (wave N x) = wave N (-x) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (wave N x), coeFn_wave N x, coeFn_wave N (-x)] with ξ h1 h2 h3
  rw [h1, Pi.star_apply, h2, h3]
  by_cases hξ : ξ ∈ KB d N
  · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, ← conj_chr]; rfl
  · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, star_zero]

/-! ### Dependence on parameters -/

theorem ccLp_tr (x : Space d) (f : Cc d) : ccLp (tr x f) = Measure.translateLp volume 2 (-x) (ccLp f) := by
  refine Lp.ext ?_
  have h := (measurePreserving_add_right (volume : Measure (Space d)) (-x)).quasiMeasurePreserving.ae_eq_comp (coeFn_ccLp f)
  filter_upwards [coeFn_ccLp (tr x f), Measure.coeFn_translateLp (mu := volume) (p := 2) (-x) (ccLp f), h] with y h1 h2 h3
  rw [h1, h2, h3]; simp [tr, sub_eq_add_neg]

theorem norm_ccLp_tr (x : Space d) (f : Cc d) : ‖ccLp (tr x f)‖ = ‖ccLp f‖ := by
  rw [ccLp_tr]; exact LinearIsometryEquiv.norm_map _ _

theorem continuous_ccLp_tr (f : Cc d) : Continuous fun x => ccLp (tr x f) := by
  simp only [ccLp_tr]
  exact (Measure.continuous_translateLp (mu := (volume : Measure (Space d))) (p := 2) ENNReal.ofNat_ne_top (ccLp f)).comp
    continuous_neg

theorem mollifier_at_eq_tr (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (z : Space d) : φ.at η z = tr z (φ.at η 0) :=
  Subtype.ext (funext fun y => by simp [Mollifier.at, tr])

theorem interaction_bdd (W : Interaction d R) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |W.toFun x| ≤ B := by
  have hc : HasCompactSupport W.toFun :=
    (isCompact_closedBall (0 : Space d) R).of_isClosed_subset (isClosed_tsupport _) W.support'
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous W.continuous'
  exact ⟨|B|, abs_nonneg B, fun x => (hB x).trans (le_abs_self B)⟩

theorem interaction_eq_zero (W : Interaction d R) {x : Space d} (hx : R < ‖x‖) : W.toFun x = 0 := by
  by_contra h
  have := W.support' (subset_tsupport _ h)
  rw [mem_closedBall_zero_iff] at this
  exact absurd hx (not_lt.2 this)

theorem interaction_uniformContinuous (W : Interaction d R) : UniformContinuous W.toFun :=
  HasCompactSupport.uniformContinuous_of_continuous
    ((isCompact_closedBall (0 : Space d) R).of_isClosed_subset (isClosed_tsupport _) W.support') W.continuous'

theorem norm_ccLp_mulAt_le (W : Interaction d R) {B : ℝ} (hB : ∀ x, |W.toFun x| ≤ B) (z : Space d) (f : Cc d) :
    ‖ccLp (W.mulAt z f)‖ ≤ B * ‖ccLp f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_ccLp (W.mulAt z f), coeFn_ccLp f] with x h1 h2
  rw [h1, h2, Interaction.mulAt, norm_mul, Complex.norm_real]
  gcongr; exact hB _

theorem n1_mulAt_le (W : Interaction d R) {B : ℝ} (hB : ∀ x, |W.toFun x| ≤ B) (z : Space d) (f : Cc d) :
    n1 (W.mulAt z f) ≤ B * n1 f := by
  rw [n1, n1, ← integral_const_mul]
  refine integral_mono (integrable_cc _).norm ((integrable_cc f).norm.const_mul B) fun x => ?_
  change ‖(W.toFun (x - z) : ℂ) * f.1 x‖ ≤ _
  rw [norm_mul, Complex.norm_real]
  gcongr; exact hB _

/-- `z ↦ W_z f` is continuous into `L²`. -/
theorem continuous_ccLp_mulAt (W : Interaction d R) (f : Cc d) : Continuous fun z => ccLp (W.mulAt z f) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  have hf : 0 < ‖ccLp f‖ + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (interaction_uniformContinuous W) (ε / (‖ccLp f‖ + 1) / 2) (by positivity)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖ccLp (W.mulAt y f) - ccLp (W.mulAt z f)‖ ≤ ε / (‖ccLp f‖ + 1) / 2 * ‖ccLp f‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (ccLp (W.mulAt y f)) (ccLp (W.mulAt z f)), coeFn_ccLp (W.mulAt y f),
      coeFn_ccLp (W.mulAt z f), coeFn_ccLp f] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
    change ‖(W.toFun (x - y) : ℂ) * f.1 x - (W.toFun (x - z) : ℂ) * f.1 x‖ ≤ _
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
    gcongr
    have h5 := h (a := x - y) (b := x - z) (by rwa [dist_sub_left])
    exact (Real.dist_eq _ _ ▸ h5).le
  refine h1.trans_lt ?_
  have h2 : ε / (‖ccLp f‖ + 1) / 2 * ‖ccLp f‖ ≤ ε / 2 := by
    rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg (ccLp f)]
  linarith

/-- `W_z f_x = (W_{z-x} f)_x` -/
theorem mulAt_tr (W : Interaction d R) (x y : Space d) (f : Cc d) : W.mulAt (x + y) (tr x f) = tr x (W.mulAt y f) :=
  Subtype.ext (funext fun u => by simp only [Interaction.mulAt, tr]; congr 3; abel)

theorem isometry_fs : Isometry fun u : Sym d => star (𝓕 u : Sym d) :=
  (starₗᵢ ℂ : Sym d ≃ₗᵢ⋆[ℂ] Sym d).isometry.comp (Lp.fourierTransformₗᵢ (Space d) ℂ).isometry

theorem continuous_fs_of {X : Type*} [TopologicalSpace X] {F : X → Cc d} (h : Continuous fun x => ccLp (F x)) :
    Continuous fun x => fs (F x) := isometry_fs.continuous.comp h

theorem continuous_ft_of {X : Type*} [TopologicalSpace X] {F : X → Cc d} (h : Continuous fun x => ccLp (F x)) :
    Continuous fun x => ft (F x) := (Lp.fourierTransformₗᵢ (Space d) ℂ).continuous.comp h

end NYMomentum.F

end
