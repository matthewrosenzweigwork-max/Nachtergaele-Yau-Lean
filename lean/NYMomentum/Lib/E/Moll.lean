module

public import NYMomentum.Lib.E.Terms
public import NYMomentum.Lib.E.Unfold

/-!
# The two-point function of the smeared and of the cut-off fields

The averages over the translations of `Tr(Γ a(h^y)* a(h^y))` for the mollifier, for the cut-off
point mass and for their difference are sums over the momentum lattice.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The Fourier transform of the mollifier at scale `η`. -/
def mh (φ : Mollifier d) (η : ℝ) (p : Space d) : ℂ :=
  ∫ x, Complex.exp (-(Complex.I * ((η * ⟪p, x⟫_ℝ : ℝ) : ℂ))) * (φ.toFun x : ℂ)

/-- The mollifier is integrable. -/
theorem integrable_moll (φ : Mollifier d) : Integrable φ.toFun :=
  φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact

/-- The Fourier transform of a translated and scaled mollifier. -/
theorem hat_at (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (z p : Space d) :
    hat (φ.at η z).1 p = Complex.exp (-(Complex.I * ((⟪p, z⟫_ℝ : ℝ) : ℂ))) * mh φ η p := by
  have hη := η.2
  set G : Space d → ℂ := fun u => Complex.exp (-(Complex.I *
    ((η.1 * ⟪p, u⟫_ℝ : ℝ) : ℂ))) * (φ.toFun u : ℂ) with hG
  have h1 : ∀ x : Space d, Complex.exp (-(Complex.I * ((⟪p, x + z⟫_ℝ : ℝ) : ℂ))) *
      (φ.at η z).1 (x + z) = Complex.exp (-(Complex.I * ((⟪p, z⟫_ℝ : ℝ) : ℂ))) *
        (((η.1 ^ d)⁻¹ : ℝ) • G (η.1⁻¹ • x)) := by
    intro x
    have h2 : (φ.at η z).1 (x + z) = (((η.1 ^ d)⁻¹ * φ.toFun (η.1⁻¹ • x) : ℝ) : ℂ) := by
      change (((η.1 ^ d)⁻¹ * φ.toFun (η.1⁻¹ • (x + z - z)) : ℝ) : ℂ) = _
      rw [add_sub_cancel_right]
    have h5 : G (η.1⁻¹ • x) = Complex.exp (-(Complex.I * ((η.1 * ⟪p, η.1⁻¹ • x⟫_ℝ : ℝ) : ℂ))) *
        (φ.toFun (η.1⁻¹ • x) : ℂ) := rfl
    rw [h2, h5, inner_add_right, inner_smul_right, ← mul_assoc η.1, mul_inv_cancel₀ hη.ne', one_mul,
      Complex.real_smul]
    push_cast
    rw [mul_add, neg_add, Complex.exp_add]
    ring
  rw [hat, ← integral_add_right_eq_self _ z]
  simp_rw [h1]
  rw [integral_const_mul, integral_smul, Measure.integral_comp_smul volume G, finrank_euclideanSpace_fin,
    smul_smul, mh]
  have h3 : (η.1 ^ d)⁻¹ * |((η.1⁻¹) ^ d)⁻¹| = 1 := by
    have h4 : 0 < η.1 ^ d := by positivity
    rw [inv_pow, inv_inv, abs_of_pos h4, inv_mul_cancel₀ h4.ne']
  rw [h3, one_smul]

/-- The Fourier transform of the mollifier is bounded by one. -/
theorem norm_mh_le (φ : Mollifier d) (η : ℝ) (p : Space d) : ‖mh φ η p‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [← φ.integral]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : -(Complex.I * ((η * ⟪p, x⟫_ℝ : ℝ) : ℂ)) = ((-(η * ⟪p, x⟫_ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  simp only [norm_mul, h, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  exact Real.norm_of_nonneg (φ.nonneg x)

/-- The integrand of `mh` is integrable. -/
theorem integrable_mh (φ : Mollifier d) (η : ℝ) (p : Space d) :
    Integrable fun x => Complex.exp (-(Complex.I * ((η * ⟪p, x⟫_ℝ : ℝ) : ℂ))) *
      (φ.toFun x : ℂ) := by
  refine (integrable_moll φ).ofReal.bdd_mul (c := 1)
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  have h : -(Complex.I * ((η * ⟪p, x⟫_ℝ : ℝ) : ℂ)) = ((-(η * ⟪p, x⟫_ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The Fourier transform of the mollifier is continuous. -/
theorem continuous_mh (φ : Mollifier d) (η : ℝ) : Continuous (mh φ η) := by
  refine continuous_of_dominated (F := fun (p : Space d) (x : Space d) =>
    Complex.exp (-(Complex.I * ((η * ⟪p, x⟫_ℝ : ℝ) : ℂ))) * (φ.toFun x : ℂ))
    (bound := fun x => ‖φ.toFun x‖) (fun p => (integrable_mh φ η p).aestronglyMeasurable)
    (fun p => ae_of_all _ fun x => ?_) (integrable_moll φ).norm (ae_of_all _ fun x => ?_)
  · have h : -(Complex.I * ((η * ⟪p, x⟫_ℝ : ℝ) : ℂ)) =
        ((-(η * ⟪p, x⟫_ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, h, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  · fun_prop

/-- The Fourier transform of the mollifier converges to one as the scale vanishes. -/
theorem tendsto_mh (φ : Mollifier d) (p : Space d) : Tendsto (fun η => mh φ η p) (𝓝 0) (𝓝 1) := by
  have h1 : mh φ 0 p = 1 := by
    have h2 : mh φ 0 p = ∫ x, ((φ.toFun x : ℝ) : ℂ) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp
    rw [h2, integral_complex_ofReal, φ.integral, Complex.ofReal_one]
  have hc : Continuous fun η : ℝ => mh φ η p := by
    refine continuous_of_dominated (F := fun (η : ℝ) (x : Space d) =>
      Complex.exp (-(Complex.I * ((η * ⟪p, x⟫_ℝ : ℝ) : ℂ))) * (φ.toFun x : ℂ))
      (bound := fun x => ‖φ.toFun x‖) (fun η => (integrable_mh φ η p).aestronglyMeasurable)
      (fun η => ae_of_all _ fun x => ?_) (integrable_moll φ).norm (ae_of_all _ fun x => ?_)
    · have h : -(Complex.I * ((η * ⟪p, x⟫_ℝ : ℝ) : ℂ)) =
          ((-(η * ⟪p, x⟫_ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, h, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    · fun_prop
  simpa [h1] using hc.tendsto 0

/-- Coefficients of the cut-off point mass. -/
theorem inner_pw_dl (S : Finset (Mode d)) (z : Torus d L) (k : Mode d) :
    ⟪pw L k, dl S z⟫_ℂ = if k ∈ S then conj (planeWave1 L k z) else 0 := by
  rw [dl, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.1 (orthonormal_pw (d := d) (L := L)), mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

/-- The coefficients of the difference between the cut-off point mass and the mollifier. -/
theorem inner_pw_diff (S : Finset (Mode d)) (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (z : Space d)
    (hs : Function.support (φ.at η z).1 ⊆ cube d L) (k : Mode d) :
    ‖⟪pw L k, dl S (cl L z) - hη L φ η z⟫_ℂ‖ ^ 2 =
      (L ^ d)⁻¹ * ‖(if k ∈ S then 1 else 0) - mh φ η (momentum L k)‖ ^ 2 := by
  have h1 : conj (planeWave1 L k (cl L z)) = ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * ((⟪momentum L k, z⟫_ℝ : ℝ) : ℂ))) := by
    rw [planeWave1_eq_chr, show chr k (cl L z) = _ from chr_coe k z, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have h2 : ⟪pw L k, dl S (cl L z) - hη L φ η z⟫_ℂ = ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * ((⟪momentum L k, z⟫_ℝ : ℝ) : ℂ))) *
        ((if k ∈ S then 1 else 0) - mh φ η (momentum L k)) := by
    rw [inner_sub_right, inner_pw_dl, hη, inner_pw_ccLp k _ hs, hat_at, h1]
    split_ifs <;> ring
  have h : -(Complex.I * ((⟪momentum L k, z⟫_ℝ : ℝ) : ℂ)) =
      ((-⟪momentum L k, z⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h2, norm_mul, norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, sq (L ^ (-(d : ℝ) / 2)), sq_normalization]

/-- The averaged quadratic form as a sum over the modes. -/
theorem hasSum_avg_qf (Γ : DensityMatrix d L) (h : H1 d L) :
    HasSum (fun k => ‖⟪pw L k, h⟫_ℂ‖ ^ 2 * Γ.N k) (∫ y, qf Γ (ah y h) ∂nvol d L) := by
  have h1 := Complex.hasSum_re (hasSum_q2 Γ h h)
  have h2 : (q2 Γ h h).re = ∫ y, qf Γ (ah y h) ∂nvol d L := by
    have h3 := integral_re (𝕜 := ℂ) (integrable_q2 Γ h h)
    exact h3.symm
  rw [h2] at h1
  refine h1.congr_fun fun k => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The averaged quadratic form is integrable over the translations. -/
theorem integrable_qf (Γ : DensityMatrix d L) (h : H1 d L) :
    Integrable (fun y => qf Γ (ah y h)) (nvol d L) :=
  (integrable_q2 Γ h h).re

end NYMomentum.E

end
