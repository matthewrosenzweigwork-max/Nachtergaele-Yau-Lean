module

public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Lib.E.Modes

/-!
# The two-point function at finite volume

Averaging over translations makes the two-point function diagonal in the plane-wave basis,
(e:two-point) of the source.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The occupation number as a value of the state. -/
theorem st_occupation (Γ : DensityMatrix d L) (k : Mode d) :
    st Γ (occupation L k) = (Γ.N k : ℂ) := by
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]
  exact (trS_star_mul_self Γ.op Γ.pos Γ.trace_one (annihilation (pw L k))).2

/-- Occupation numbers are nonnegative. -/
theorem N_nonneg (Γ : DensityMatrix d L) (k : Mode d) : 0 ≤ Γ.N k :=
  (trS_star_mul_self Γ.op Γ.pos Γ.trace_one (annihilation (pw L k))).1

/-- Occupation numbers are at most one. -/
theorem N_le_one (Γ : DensityMatrix d L) (k : Mode d) : Γ.N k ≤ 1 := by
  have h := (norm_st_le Γ (occupation L k)).trans (norm_occupation_le k)
  rw [st_occupation, Complex.norm_real, Real.norm_of_nonneg (N_nonneg Γ k)] at h
  exact h

/-- The averaged two-point function on `L²(Λ)`. -/
def q2 (Γ : DensityMatrix d L) (f g : H1 d L) : ℂ :=
  ∫ y, st Γ ((annihilation (trn y f)).adjoint ∘L annihilation (trn y g)) ∂nvol d L

/-- The operator in the two-point function depends continuously on the translation. -/
theorem continuous_q2_integrand (f g : H1 d L) : Continuous fun y : Torus d L =>
    (annihilation (trn y f)).adjoint ∘L annihilation (trn y g) :=
  ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Fock d L) (F := Fock d L)).continuous.comp
    ((annL d L).continuous.comp (continuous_trn f))).clm_comp
    ((annL d L).continuous.comp (continuous_trn g))

/-- The two-point function is integrable over the translations. -/
theorem integrable_q2 (Γ : DensityMatrix d L) (f g : H1 d L) : Integrable (fun y =>
    st Γ ((annihilation (trn y f)).adjoint ∘L annihilation (trn y g))) (nvol d L) :=
  ((st Γ).continuous.comp (continuous_q2_integrand f g)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The two-point function is bounded by the product of the norms. -/
theorem norm_q2_le (Γ : DensityMatrix d L) (f g : H1 d L) : ‖q2 Γ f g‖ ≤ ‖f‖ * ‖g‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := nvol d L) (C := ‖f‖ * ‖g‖)
    (f := fun y => st Γ ((annihilation (trn y f)).adjoint ∘L annihilation (trn y g)))
    (ae_of_all _ fun y => by
      refine (norm_st_le Γ _).trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      rw [LinearIsometryEquiv.norm_map]
      refine mul_le_mul ?_ ?_ (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _)
      · exact (norm_annihilation_le _).trans_eq (LinearIsometry.norm_map _ _)
      · exact (norm_annihilation_le _).trans_eq (LinearIsometry.norm_map _ _))
  simpa [q2] using h

/-- The two-point function as a linear functional of the first argument. -/
def q2L (Γ : DensityMatrix d L) (g : H1 d L) : H1 d L →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => q2 Γ f g
      map_add' := fun f f' => by
        rw [q2, q2, q2, ← integral_add (integrable_q2 Γ f g) (integrable_q2 Γ f' g)]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [map_add, annihilation_add, ContinuousLinearMap.add_comp]
      map_smul' := fun c f => by
        rw [q2, q2, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [map_smul, annihilation_smul, map_smulₛₗ, Complex.conj_conj,
          ContinuousLinearMap.smul_comp, smul_eq_mul] } ‖g‖
    fun f => by rw [mul_comm]; exact norm_q2_le Γ f g

/-- The two-point function as an antilinear functional of the second argument. -/
def q2R (Γ : DensityMatrix d L) (f : H1 d L) : H1 d L →L⋆[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => q2 Γ f g
      map_add' := fun g g' => by
        rw [q2, q2, q2, ← integral_add (integrable_q2 Γ f g) (integrable_q2 Γ f g')]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [map_add, annihilation_add, ContinuousLinearMap.comp_add]
      map_smul' := fun c g => by
        rw [q2, q2, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [map_smul, annihilation_smul, ContinuousLinearMap.comp_smul, smul_eq_mul] } ‖f‖
    fun g => norm_q2_le Γ f g

/-- The two-point function of two plane waves. -/
theorem q2_pw (Γ : DensityMatrix d L) (k l : Mode d) :
    q2 Γ (pw L k) (pw L l) = if k = l then (Γ.N k : ℂ) else 0 := by
  have h : ∀ y : Torus d L, st Γ ((annihilation (trn y (pw L k))).adjoint ∘L
      annihilation (trn y (pw L l))) = (conj (chr k y) * chr l y) *
        st Γ ((annihilation (pw L k)).adjoint ∘L annihilation (pw L l)) := fun y => by
    simp only [trn_pw, annihilation_smul, map_smulₛₗ, Complex.conj_conj,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_eq_mul, RingHom.id_apply]
    ring
  rw [q2, integral_congr_ae (ae_of_all _ h), integral_mul_const, integral_chr]
  split_ifs with hkl
  · subst hkl
    rw [one_mul]; exact st_occupation Γ k
  · rw [zero_mul]

/-- **The two-point function is diagonal in the momentum.** -/
theorem hasSum_q2 (Γ : DensityMatrix d L) (f g : H1 d L) :
    HasSum (fun k => ⟪pw L k, f⟫_ℂ * conj ⟪pw L k, g⟫_ℂ * (Γ.N k : ℂ)) (q2 Γ f g) := by
  have hb : ∀ h : H1 d L, HasSum (fun k => ⟪pw L k, h⟫_ℂ • pw L k) h := fun h => by
    have := (A.torusBasis d L).hasSum_repr h
    simpa only [HilbertBasis.repr_apply_apply, ← pw_eq] using this
  have h1 : ∀ k, q2 Γ (pw L k) g = conj ⟪pw L k, g⟫_ℂ * (Γ.N k : ℂ) := fun k => by
    have h2 := (hb g).mapL (q2R Γ (pw L k))
    refine h2.unique ?_
    have h3 : ∀ l, q2R Γ (pw L k) (⟪pw L l, g⟫_ℂ • pw L l) =
        conj ⟪pw L l, g⟫_ℂ * if k = l then (Γ.N k : ℂ) else 0 := fun l => by
      rw [map_smulₛₗ, smul_eq_mul]
      exact congrArg _ (q2_pw Γ k l)
    simp only [h3]
    convert hasSum_single k fun l hl => ?_ using 1
    · simp
    · rw [ite_eq_right (Ne.symm hl), mul_zero]
  have h4 := (hb f).mapL (q2L Γ g)
  refine h4.congr_fun fun k => ?_
  rw [map_smul, smul_eq_mul]
  change _ = _ * q2 Γ (pw L k) g
  rw [h1, mul_assoc]

/-- An integral against the momentum measure as a sum over the modes. -/
theorem hasSum_momentumMeasure (Γ : DensityMatrix d L) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : Space d → E} (hF : Integrable F Γ.momentumMeasure) :
    HasSum (fun k => ((L ^ d)⁻¹ * Γ.N k) • F (momentum L k)) (∫ p, F p ∂Γ.momentumMeasure) := by
  have hL : 0 < L := Fact.out
  have hc : ENNReal.ofReal ((L ^ d)⁻¹) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [DensityMatrix.momentumMeasure] at hF ⊢
  have hF' := (integrable_smul_measure hc ENNReal.ofReal_ne_top).1 hF
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  refine ((hasSum_integral_measure hF').const_smul ((L ^ d)⁻¹)).congr_fun fun k => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (N_nonneg Γ k), smul_smul]

/-- The Fourier transform of a function in `Cc d` is continuous. -/
theorem continuous_hat (f : Cc d) : Continuous (hat f.1) := by
  have hi : Integrable f.1 := f.2.1.integrable_of_hasCompactSupport f.2.2
  refine continuous_of_dominated (bound := fun x => ‖f.1 x‖) (fun p => ?_) (fun p => ?_) hi.norm
    (ae_of_all _ fun x => by fun_prop)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hi.aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [norm_mul, ← mul_neg, ← Complex.ofReal_neg, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      one_mul]

/-- The Fourier transform of a function in `Cc d` is bounded. -/
theorem norm_hat_le (f : Cc d) (p : Space d) : ‖hat f.1 p‖ ≤ ∫ x, ‖f.1 x‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ‖_ * _‖ = _
  rw [norm_mul, ← mul_neg, ← Complex.ofReal_neg, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    one_mul]

/-- **(e:two-point)** at finite volume, for functions supported in the cube. -/
theorem avgWord_two_point (Γ : DensityMatrix d L) [IsFiniteMeasure Γ.momentumMeasure] (f g : Cc d)
    (hf : Function.support f.1 ⊆ cube d L) (hg : Function.support g.1 ⊆ cube d L) :
    Γ.avgWord [(true, f), (false, g)] =
      ∫ p, hat f.1 p * conj (hat g.1 p) ∂Γ.momentumMeasure := by
  have h1 : Γ.avgWord [(true, f), (false, g)] =
      q2 Γ (resLp d L (ccLp f)) (resLp d L (ccLp g)) := by
    rw [avgWord_eq, q2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change st Γ _ = st Γ _
    rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
      mul_one, letterOp_eq, letterOp_eq]
    rfl
  have hi : Integrable (fun p => hat f.1 p * conj (hat g.1 p)) Γ.momentumMeasure := by
    refine Integrable.of_bound (C := (∫ x, ‖f.1 x‖) * ∫ x, ‖g.1 x‖) ?_ (ae_of_all _ fun p => ?_)
    · exact ((continuous_hat f).mul
        (Complex.continuous_conj.comp (continuous_hat g))).aestronglyMeasurable
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (norm_hat_le f p) (norm_hat_le g p) (norm_nonneg _)
        ((norm_nonneg _).trans (norm_hat_le f p))
  rw [h1]
  refine (hasSum_q2 Γ _ _).unique ((hasSum_momentumMeasure Γ hi).congr_fun fun k => ?_)
  rw [inner_pw_ccLp k f hf, inner_pw_ccLp k g hg, map_mul, Complex.conj_ofReal, Complex.real_smul,
    ← sq_normalization]
  push_cast
  ring

end NYMomentum.E

end
