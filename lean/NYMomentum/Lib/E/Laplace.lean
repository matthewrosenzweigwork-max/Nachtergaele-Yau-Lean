module

public import NYMomentum.Defs.CcSmoothLap
public import NYMomentum.Defs.CcSmoothToCc
public import NYMomentum.Lib.E.Compare
public import NYMomentum.Lib.E.Kinetic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The Laplacian in Fourier space

The Fourier transform of `Δ f` is `-|p|² f̂(p)`, so the boxed function `-½ Δ f` is the kinetic
energy applied to the boxed function `f`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ}

/-- The exponential in the Fourier transform. -/
@[expose] noncomputable def ex (p x : Space d) : ℂ := Complex.exp (-(Complex.I * ((⟪p, x⟫_ℝ : ℝ) : ℂ)))

/-- The derivative of the exponential. -/
theorem hasFDerivAt_ex (p x : Space d) :
    HasFDerivAt (ex p) (((-Complex.I * ex p x) : ℂ) •
      (Complex.ofRealCLM ∘L (innerSL ℝ p))) x := by
  have h1 : HasFDerivAt (fun y : Space d => ((⟪p, y⟫_ℝ : ℝ) : ℂ))
      (Complex.ofRealCLM ∘L (innerSL ℝ p)) x :=
    (Complex.ofRealCLM ∘L (innerSL ℝ p)).hasFDerivAt
  have h2 := ((h1.const_mul Complex.I).neg).cexp
  refine h2.congr_fderiv ?_
  ext v
  simp only [ex, smul_apply, neg_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- The exponential is continuous. -/
theorem continuous_ex (p : Space d) : Continuous (ex p) := by
  unfold ex; fun_prop

/-- Integration by parts in one direction. -/
theorem integral_ex_mul_fderiv (p v : Space d) {g : Space d → ℂ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) :
    ∫ x, ex p x * fderiv ℝ g x v = (Complex.I * ((⟪p, v⟫_ℝ : ℝ) : ℂ)) * ∫ x, ex p x * g x := by
  have e1 : ∀ x, fderiv ℝ (ex p) x v = -(Complex.I * ((⟪p, v⟫_ℝ : ℝ) : ℂ)) * ex p x := by
    intro x
    rw [(hasFDerivAt_ex p x).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  have hg' : Continuous fun x => fderiv ℝ g x v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc' : HasCompactSupport fun x => fderiv ℝ g x v := hc.fderiv_apply ℝ v
  have i1 : Integrable fun x => ex p x * fderiv ℝ g x v :=
    ((continuous_ex p).mul hg').integrable_of_hasCompactSupport hc'.mul_left
  have i2 : Integrable fun x => ex p x * g x :=
    ((continuous_ex p).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have i3 : Integrable fun x => fderiv ℝ (ex p) x v * g x := by
    simp_rw [e1, mul_assoc]
    exact i2.const_mul _
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i3 i1 i2
    (fun x _ => (hasFDerivAt_ex p x).differentiableAt)
    (fun x _ => hg.differentiable one_ne_zero x)]
  simp_rw [e1, mul_assoc]
  rw [integral_const_mul, neg_mul, neg_neg, mul_assoc]

/-- **The Fourier transform of the Laplacian.** -/
theorem hat_lap (f : CcSmooth d) (p : Space d) :
    hat f.lap.1 p = -((‖p‖ ^ 2 : ℝ) : ℂ) * hat f.toCc.1 p := by
  set b := stdOrthonormalBasis ℝ (Space d)
  have hf2 : ContDiff ℝ 2 f.1 := f.2.1.of_le (WithTop.coe_le_coe.2 le_top)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f.1) := hf2.fderiv_right (m := 1) (by norm_num)
  have hg : ∀ v, ContDiff ℝ 1 fun x => fderiv ℝ f.1 x v := fun v => hf1.clm_apply contDiff_const
  have hc : ∀ v, HasCompactSupport fun x => fderiv ℝ f.1 x v := fun v => f.2.2.fderiv_apply ℝ v
  have h1 : ∀ x, f.lap.1 x = ∑ i, fderiv ℝ (fun y => fderiv ℝ f.1 y (b i)) x (b i) := by
    intro x
    change Laplacian.laplacian f.1 x = _
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply
      ((hf1.differentiable one_ne_zero) x) (differentiableAt_const _)]
    simp
    rfl
  have h2 : ∀ i, ∫ x, ex p x * fderiv ℝ (fun y => fderiv ℝ f.1 y (b i)) x (b i) =
      -((⟪p, b i⟫_ℝ ^ 2 : ℝ) : ℂ) * ∫ x, ex p x * f.1 x := by
    intro i
    rw [integral_ex_mul_fderiv p (b i) (hg (b i)) (hc (b i)),
      integral_ex_mul_fderiv p (b i) (hf2.of_le one_le_two) f.2.2, ← mul_assoc]
    congr 1
    push_cast
    linear_combination ((⟪p, b i⟫_ℝ : ℝ) : ℂ) ^ 2 * Complex.I_mul_I
  have h3 : ∀ i, Integrable fun x => ex p x * fderiv ℝ (fun y => fderiv ℝ f.1 y (b i)) x (b i) :=
    fun i => ((continuous_ex p).mul (((hg (b i)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport ((hc (b i)).fderiv_apply ℝ (b i)).mul_left
  change ∫ x, ex p x * f.lap.1 x = -((‖p‖ ^ 2 : ℝ) : ℂ) * ∫ x, ex p x * f.1 x
  simp_rw [h1, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => h3 i, Finset.sum_congr rfl fun i _ => h2 i,
    ← Finset.sum_mul, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
  congr 3
  have h4 := b.sum_sq_norm_inner_left p
  rw [← h4]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

variable {L : ℝ} [Fact (0 < L)]

/-- **The boxed function `-½ Δ f`** is the kinetic energy applied to the boxed function `f`. -/
theorem isKin_tf (f : CcSmooth d) (hf : Function.support f.toCc.1 ⊆ cube d L)
    (hf' : Function.support f.lap.1 ⊆ cube d L) (y : Torus d L) :
    IsKin (tf L f.toCc y) ((-(1 / 2) : ℂ) • tf L f.lap y) := by
  intro k
  have h : ∀ g : Cc d, ⟪pw L k, tf L g y⟫_ℂ = conj (chr k y) * ⟪pw L k, resLp d L (ccLp g)⟫_ℂ := by
    intro g
    have h1 : pw L k = chr k y • trn y (pw L k) := by
      rw [trn_pw, smul_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_chr]
      simp
    calc ⟪pw L k, tf L g y⟫_ℂ = ⟪chr k y • trn y (pw L k), tf L g y⟫_ℂ := by rw [← h1]
      _ = _ := by rw [inner_smul_left, tf, LinearIsometry.inner_map_map]
  rw [inner_smul_right, h, h, inner_pw_ccLp k _ hf, inner_pw_ccLp k _ hf', hat_lap]
  push_cast
  ring

end NYMomentum.E

end
