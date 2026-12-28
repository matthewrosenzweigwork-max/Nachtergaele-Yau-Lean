module

public import NYMomentum.Lib.B.OccupationFourier
public import NYMomentum.Lib.E.AvgState

/-!
# Plane waves, translations and Fourier transforms

Translations multiply plane waves by characters, and the coefficients of a boxed function in the
plane-wave basis are values of its Fourier transform.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The character `e^{i p·y}` of the torus. -/
def chr (k : Mode d) (y : Torus d L) : ℂ := ∏ i, AddCircle.fourier (k i) (y i)

omit [Fact (0 < L)] in
/-- Characters are continuous. -/
theorem continuous_chr (k : Mode d) : Continuous (chr k : Torus d L → ℂ) := by
  unfold chr; fun_prop

omit [Fact (0 < L)] in
/-- Characters have modulus one. -/
theorem norm_chr (k : Mode d) (y : Torus d L) : ‖chr k y‖ = 1 := by
  rw [chr, norm_prod]
  exact Finset.prod_eq_one fun i _ => Circle.norm_coe _

/-- The plane wave is a multiple of the character. -/
theorem planeWave1_eq_chr (k : Mode d) (x : Torus d L) :
    planeWave1 L k x = ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * chr k x := rfl

omit [Fact (0 < L)] in
/-- The character at a difference. -/
theorem chr_sub (k : Mode d) (x y : Torus d L) : chr k (x - y) = conj (chr k y) * chr k x := by
  rw [chr, chr, chr, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, AddCircle.fourier_apply, zsmul_sub, sub_eq_add_neg, AddCircle.toCircle_add,
    Circle.coe_mul, AddCircle.fourier_neg', mul_comm]
  rfl

/-- The square of the normalization. -/
theorem sq_normalization : ((L ^ (-(d : ℝ) / 2) : ℝ)) * (L ^ (-(d : ℝ) / 2) : ℝ) = (L ^ d)⁻¹ := by
  have hL : 0 < L := Fact.out
  rw [← Real.rpow_add hL, ← Real.rpow_natCast, ← Real.rpow_neg hL.le]
  congr 1; ring

/-- Pointwise formula for the plane-wave vectors. -/
theorem pw_ae (k : Mode d) : (pw L k : Torus d L → ℂ) =ᵐ[volume] planeWave1 L k :=
  (memLp_planeWave1 k).coeFn_toLp

/-- Translations multiply plane waves by a character. -/
theorem trn_pw (y : Torus d L) (k : Mode d) : trn y (pw L k) = conj (chr k y) • pw L k := by
  refine Lp.ext ?_
  have h := (measurePreserving_sub_right (volume : Measure (Torus d L)) y).quasiMeasurePreserving.ae
    (pw_ae (L := L) k)
  filter_upwards [trn_ae y (pw L k), h, pw_ae (L := L) k, Lp.coeFn_smul (conj (chr k y)) (pw L k)]
    with x h1 h2 h3 h4
  rw [h1, h2, h4, Pi.smul_apply, h3, planeWave1_eq_chr, planeWave1_eq_chr, chr_sub, smul_eq_mul]
  ring

/-- Characters are orthonormal for the normalized volume. -/
theorem integral_chr (k l : Mode d) :
    ∫ y : Torus d L, conj (chr k y) * chr l y ∂nvol d L = if k = l then 1 else 0 := by
  have h := orthonormal_iff_ite.1 (orthonormal_pw (d := d) (L := L)) k l
  rw [← h, L2.inner_def, integral_nvol, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [pw_ae (L := L) k, pw_ae (L := L) l] with x h1 h2
  rw [h1, h2, RCLike.inner_apply', planeWave1_eq_chr, planeWave1_eq_chr, map_mul,
    Complex.conj_ofReal, Complex.real_smul, ← sq_normalization]
  push_cast
  ring

omit [Fact (0 < L)] in
/-- The character at the class of a point of `ℝ^d`. -/
theorem chr_coe (k : Mode d) (x : Space d) :
    chr k (fun i => ((x.ofLp i : ℝ) : AddCircle L)) =
      Complex.exp (Complex.I * ((⟪momentum L k, x⟫_ℝ : ℝ) : ℂ)) := by
  rw [chr, PiLp.inner_apply]
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [AddCircle.fourier_coe_apply]
  congr 1
  simp only [momentum, RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- The character at a point of the torus, through the representative. -/
theorem chr_eq_rep (k : Mode d) (x : Torus d L) :
    chr k x = Complex.exp (Complex.I * ((⟪momentum L k, rep x⟫_ℝ : ℝ) : ℂ)) := by
  rw [← chr_coe k (rep x)]
  congr 1
  exact funext fun i => (coe_rep x i).symm

/-- Coefficients of a restricted function in the plane-wave basis. -/
theorem inner_pw_resLp (k : Mode d) (f : OneP d) :
    ⟪pw L k, resLp d L f⟫_ℂ = ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ∫ x in cube d L, Complex.exp (-(Complex.I * ((⟪momentum L k, x⟫_ℝ : ℝ) : ℂ))) * f x := by
  have hm := measurePreserving_rep (d := d) (L := L)
  rw [← hm.map_eq, integral_map hm.aemeasurable (by
    rw [hm.map_eq]
    refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    exact (Lp.aestronglyMeasurable f).restrict), L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [pw_ae (L := L) k, resLp_ae (L := L) f] with x h1 h2
  rw [h1, h2, RCLike.inner_apply', planeWave1_eq_chr, chr_eq_rep, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  ring

/-- Coefficients of a boxed function: values of the Fourier transform. -/
theorem inner_pw_ccLp (k : Mode d) (f : Cc d) (hf : Function.support f.1 ⊆ cube d L) :
    ⟪pw L k, resLp d L (ccLp f)⟫_ℂ =
      ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * hat f.1 (momentum L k) := by
  rw [inner_pw_resLp, hat]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cube d L)
    (f := fun x => Complex.exp (-(Complex.I * ((⟪momentum L k, x⟫_ℝ : ℝ) : ℂ))) * f.1 x)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (s := cube d L)
      (MemLp.coeFn_toLp (f.2.1.memLp_of_hasCompactSupport (μ := volume) (p := 2) f.2.2))]
      with x hx
    rw [show (ccLp f : Space d → ℂ) x = f.1 x from hx]
  · intro x hx
    have : f.1 x = 0 := by
      by_contra h
      exact hx (hf h)
    simp [this]

end NYMomentum.E

end
