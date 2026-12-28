module

public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import NYMomentum.Lib.F.Terms
public import NYMomentum.Lib.Shared.LimitState

/-!
# From a limit state to fields in the momentum representation

A `LimitState θ μ` gives an `MState` with two-point measure the image of `μ` under `p ↦ ξ = p/2π`. The two-point function is extended from
`C_c` to `L²` by density, using (e:pauli) and Plancherel (tex 1486-1492).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate FourierTransform

@[expose] public noncomputable section

namespace NYMomentum.F

open Shared

variable {d : ℕ} {θ : Word d → ℂ} {μ : Measure (Space d)}

/-- the image of `μ` under `p ↦ p/2π` -/
def scaled (μ : Measure (Space d)) : Measure (Space d) := μ.map fun p => (2 * Real.pi)⁻¹ • p

theorem measurable_scale : Measurable fun p : Space d => (2 * Real.pi)⁻¹ • p := by fun_prop

instance [IsFiniteMeasure μ] : IsFiniteMeasure (scaled μ) := by unfold scaled; infer_instance

theorem two_pi_inv_ne_zero : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'

/-- (e:pauli) in the variable `ξ` -/
theorem scaled_le (h : μ ≤ ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume) : scaled μ ≤ volume := by
  refine (Measure.map_mono h measurable_scale).trans (le_of_eq ?_)
  have hp : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  rw [Measure.map_smul _ measurable_scale.aemeasurable, Measure.map_addHaar_smul volume two_pi_inv_ne_zero, finrank_euclideanSpace, Fintype.card_fin,
    smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le), inv_pow, inv_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne',
    ENNReal.ofReal_one, one_smul]

theorem hat_eq (f : Cc d) (p : Space d) : hat f.1 p = 𝓕 f.1 ((2 * Real.pi)⁻¹ • p) := by
  rw [hat, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  congr 2
  rw [real_inner_smul_right, real_inner_comm x p]
  have : (-2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x, p⟫_ℝ) : ℝ) = -⟪x, p⟫_ℝ := by
    field_simp
  rw [this]; push_cast; ring

/-- the inclusion of `L²(dξ)` in `L²(κ)` for `κ ≤ dξ` -/
def incl {κ : Measure (Space d)} (h : κ ≤ volume) : Sym d →L[ℂ] Lp ℂ 2 κ :=
  LinearMap.mkContinuous
    { toFun := fun u => ((Lp.memLp u).mono_measure h).toLp u
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ ((Measure.absolutelyContinuous_of_le h).ae_le (Lp.coeFn_add u v))
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ ((Measure.absolutelyContinuous_of_le h).ae_le (Lp.coeFn_smul c u)) }
    1 fun u => by
      rw [one_mul, Lp.norm_def u]
      refine (Lp.norm_toLp _ ((Lp.memLp u).mono_measure h)).trans_le ?_
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure _ h)

theorem norm_incl_sq {κ : Measure (Space d)} (h : κ ≤ volume) (u : Sym d) : ‖incl h u‖ ^ 2 = ∫ ξ, ‖u ξ‖ ^ 2 ∂κ := by
  have h1 : (incl h u : Space d → ℂ) =ᵐ[κ] u := MemLp.coeFn_toLp ((Lp.memLp u).mono_measure h)
  have h2 := @inner_self_eq_norm_sq ℂ _ _ _ _ (incl h u)
  rw [← h2, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [h1] with ξ hξ
  rw [hξ]; exact inner_self_eq_norm_sq (𝕜 := ℂ) (u ξ)

variable (S : LimitState θ μ)

/-- `‖a(f) ψ‖ ≤ ‖f‖ ‖ψ‖`, from (e:car) -/
theorem norm_a_apply_le (f : OneP d) (ψ : S.H) : ‖S.a f ψ‖ ≤ ‖f‖ * ‖ψ‖ := by
  have h := congrArg (fun A : S.H →L[ℂ] S.H => ⟪ψ, A ψ⟫_ℂ) (S.car f f)
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right] at h
  rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h1 : ‖(S.a f).adjoint ψ‖ ^ 2 + ‖S.a f ψ‖ ^ 2 = ‖f‖ ^ 2 * ‖ψ‖ ^ 2 := by exact_mod_cast h
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow]
  linarith [sq_nonneg ‖(S.a f).adjoint ψ‖]

/-- the field as a bounded conjugate linear map -/
def aL : OneP d →L⋆[ℂ] (S.H →L[ℂ] S.H) :=
  S.a.mkContinuous 1 fun f => by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (norm_a_apply_le S f)

/-- the inverse Fourier transform -/
def invF (d : ℕ) : Sym d →L[ℂ] OneP d := (Lp.fourierTransformₗᵢ (Space d) ℂ).symm.toLinearIsometry.toContinuousLinearMap

theorem invF_ft (f : Cc d) : invF d (ft f) = ccLp f := (Lp.fourierTransformₗᵢ (Space d) ℂ).symm_apply_apply (ccLp f)

theorem norm_invF (u : Sym d) : ‖invF d u‖ = ‖u‖ := (Lp.fourierTransformₗᵢ (Space d) ℂ).symm.norm_map u

/-- annihilation operators as functions of the symbol -/
def anS : Sym d →L[ℂ] (S.H →L[ℂ] S.H) :=
  ((aL S).comp (invF d)).comp ((starₗᵢ ℂ : Sym d ≃ₗᵢ⋆[ℂ] Sym d).toLinearIsometry.toContinuousLinearMap)

/-- creation operators as functions of the symbol -/
def crS : Sym d →L[ℂ] (S.H →L[ℂ] S.H) :=
  ((ContinuousLinearMap.adjoint : (S.H →L[ℂ] S.H) ≃ₗᵢ⋆[ℂ] (S.H →L[ℂ] S.H)).toLinearIsometry.toContinuousLinearMap).comp
    ((aL S).comp (invF d))

theorem anS_apply (u : Sym d) : anS S u = S.a (invF d (star u)) := rfl

theorem crS_apply (u : Sym d) : crS S u = (S.a (invF d u)).adjoint := rfl

theorem anS_fs (f : Cc d) : anS S (fs f) = S.a (ccLp f) := by rw [anS_apply, fs, star_star, invF_ft]

theorem crS_ft (f : Cc d) : crS S (ft f) = (S.a (ccLp f)).adjoint := by rw [crS_apply, invF_ft]

theorem anS_surj (f : OneP d) : ∃ u : Sym d, anS S u = S.a f :=
  ⟨star ((Lp.fourierTransformₗᵢ (Space d) ℂ) f), by
    rw [anS_apply, star_star]; congr 1; exact (Lp.fourierTransformₗᵢ (Space d) ℂ).symm_apply_apply f⟩

/-- (e:limtwo) for `f = g ∈ C_c`, in the variable `ξ` -/
theorem two_point_cc (f : Cc d) : ‖S.a (ccLp f) S.Ω‖ ^ 2 = ∫ ξ, ‖fs f ξ‖ ^ 2 ∂(scaled μ) := by
  have hc : Continuous (𝓕 f.1 : Space d → ℂ) := (integrable_cc f).continuous_fourier
  have h1 : ∫ ξ, ‖fs f ξ‖ ^ 2 ∂(scaled μ) = ∫ ξ, ‖𝓕 f.1 ξ‖ ^ 2 ∂(scaled μ) := by
    refine integral_congr_ae ?_
    filter_upwards [(Measure.absolutelyContinuous_of_le (scaled_le S.pauli)).ae_le (coeFn_fs f)] with ξ h
    rw [h, RCLike.norm_conj]
  have h2 := S.two_point f f
  rw [inner_self_eq_norm_sq_to_K] at h2
  have h3 : ∫ p, hat f.1 p * conj (hat f.1 p) ∂μ = ((∫ p, ‖hat f.1 p‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h3] at h2
  have h4 : ‖S.a (ccLp f) S.Ω‖ ^ 2 = ∫ p, ‖hat f.1 p‖ ^ 2 ∂μ := by
    apply Complex.ofReal_injective
    rw [← h2]; push_cast; rfl
  have h5 : Continuous fun ξ => ‖𝓕 f.1 ξ‖ ^ 2 := hc.norm.pow 2
  rw [h4, h1, scaled, integral_map measurable_scale.aemeasurable h5.aestronglyMeasurable]
  simp only [hat_eq]

/-- `{ccLp f}` is dense in `L²` -/
theorem denseRange_ccLp : DenseRange (ccLp : Cc d → OneP d) := by
  refine (Lp.dense_hasCompactSupport_contDiff (E := Space d) (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top).mono ?_
  rintro u ⟨g, hg, hg1, hg2⟩
  refine ⟨⟨g, hg2.continuous, hg1⟩, Lp.ext ?_⟩
  exact (coeFn_ccLp _).trans hg.symm

/-- (e:limtwo) for all symbols -/
theorem two_point_sym (u : Sym d) : ‖anS S u S.Ω‖ ^ 2 = ∫ ξ, ‖u ξ‖ ^ 2 ∂(scaled μ) := by
  rw [← norm_incl_sq (scaled_le S.pauli)]
  have hd : DenseRange (fs : Cc d → Sym d) :=
    ((starₗᵢ ℂ : Sym d ≃ₗᵢ⋆[ℂ] Sym d).surjective.denseRange).comp
      (((Lp.fourierTransformₗᵢ (Space d) ℂ).surjective.denseRange).comp denseRange_ccLp
        (Lp.fourierTransformₗᵢ (Space d) ℂ).continuous) (starₗᵢ ℂ : Sym d ≃ₗᵢ⋆[ℂ] Sym d).continuous
  refine hd.induction_on (p := fun u => ‖anS S u S.Ω‖ ^ 2 = ‖incl (scaled_le S.pauli) u‖ ^ 2) u (isClosed_eq ?_ ?_) fun f => ?_
  · exact (((anS S).continuous.clm_apply continuous_const).norm).pow 2
  · exact ((incl (scaled_le S.pauli)).continuous.norm).pow 2
  · rw [anS_fs, norm_incl_sq, two_point_cc]

/-- the fields of a limit state in the momentum representation -/
def toM : MState (scaled μ) where
  H := S.H
  Ω := S.Ω
  an := anS S
  cr := crS S
  norm_Ω := S.norm_Ω
  norm_an := fun u => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun ψ => ?_
    have h := norm_a_apply_le S (invF d (star u)) ψ
    rwa [norm_invF, norm_star] at h
  cr_eq := fun u => by rw [crS_apply, anS_apply, star_star]
  anti := fun u v ψ => by
    have h := congrArg (fun A : S.H →L[ℂ] S.H => A ψ) (S.car_ann (invF d (star u)) (invF d (star v)))
    exact eq_neg_of_add_eq_zero_left h
  two := two_point_sym S
  le := scaled_le S.pauli

theorem rep_toM : (toM S).Rep θ := by
  intro w
  rw [S.word]
  have h : (fun l : Bool × Cc d => if l.1 then (toM S).cr (ft l.2) else (toM S).an (fs l.2)) =
      fun l => if l.1 then (S.a (ccLp l.2)).adjoint else S.a (ccLp l.2) := by
    funext l
    by_cases hl : l.1
    · exact (ite_eq_left hl).trans ((crS_ft S l.2).trans (ite_eq_left hl).symm)
    · exact (ite_eq_right hl).trans ((anS_fs S l.2).trans (ite_eq_right hl).symm)
  rw [h]; rfl

end NYMomentum.F

end
