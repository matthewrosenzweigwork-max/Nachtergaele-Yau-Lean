module

public import NYMomentum.Defs.BoxWave
public import NYMomentum.Lib.B.Insert
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fourier transform on the box

`⟪u_p, g⟫` for `u_p(x) = e^{ip·x}` on the centred box is the Fourier transform on `ℝ^d` of the
extension of `g` by zero; Plancherel's identity in `p`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate FourierTransform

public section

namespace NYMomentum.I

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The centred half-open box in `ℝ^d`. -/
@[expose] def cbox (d : ℕ) (L : ℝ) : Set (Space d) :=
  {y | ∀ i, y.ofLp i ∈ Set.Ico (-(L / 2)) (-(L / 2) + L)}

/-- The covering map `ℝ^d → Λ`. -/
@[expose] def cov (d : ℕ) (L : ℝ) (y : Space d) : Torus d L := fun i => (y.ofLp i : AddCircle L)

theorem cbox_eq (d : ℕ) (L : ℝ) : cbox d L = (WithLp.ofLp : Space d → Fin d → ℝ) ⁻¹'
    (Set.univ.pi fun _ => Set.Ico (-(L / 2)) (-(L / 2) + L)) := by
  ext y; simp [cbox]

omit [Fact (0 < L)] in
theorem measurableSet_cbox : MeasurableSet (cbox d L) := by
  rw [cbox_eq]
  exact (PiLp.volume_preserving_ofLp (Fin d)).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

omit [Fact (0 < L)] in
theorem continuous_cov : Continuous (cov d L) :=
  continuous_pi fun i => (AddCircle.continuous_mk' L).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

theorem rep_cov {y : Space d} (hy : y ∈ cbox d L) : rep (cov d L y) = y := by
  refine PiLp.ext fun i => ?_
  change ((AddCircle.equivIco L (-(L / 2)) (y.ofLp i : AddCircle L)) : ℝ) = y.ofLp i
  rw [AddCircle.equivIco_coe_eq (hy i)]

theorem cov_rep (x : Torus d L) : cov d L (rep x) = x :=
  funext fun i => (AddCircle.equivIco L (-(L / 2))).symm_apply_apply (x i)

/-- The covering map preserves the measure from the centred box. -/
theorem measurePreserving_cov :
    MeasurePreserving (cov d L) (volume.restrict (cbox d L)) volume := by
  have h1 : MeasurePreserving (fun (y : Fin d → ℝ) (i : Fin d) => (y i : AddCircle L))
      (Measure.pi fun _ : Fin d => volume.restrict (Set.Ico (-(L / 2)) (-(L / 2) + L))) volume := by
    refine measurePreserving_pi _ _ fun _ => ?_
    have h := AddCircle.measurePreserving_mk L (-(L / 2))
    rwa [← restrict_Ico_eq_restrict_Ioc] at h
  rw [← Measure.restrict_pi_pi] at h1
  have h2 := (PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage
    (s := Set.univ.pi fun _ => Set.Ico (-(L / 2)) (-(L / 2) + L))
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  rw [← cbox_eq] at h2
  exact h1.comp h2

/-- Extension by zero of a function on the box. -/
@[expose] noncomputable def ext0 (g : Torus d L → ℂ) : Space d → ℂ :=
  (cbox d L).indicator fun y => g (cov d L y)

theorem memLp_ext0 {g : Torus d L → ℂ} {p : ℝ≥0∞} (hg : MemLp g p) : MemLp (ext0 g) p := by
  rw [ext0, memLp_indicator_iff_restrict measurableSet_cbox.nullMeasurableSet]
  exact hg.comp_measurePreserving measurePreserving_cov

theorem integral_cov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Torus d L → E} (hF : AEStronglyMeasurable F volume) :
    ∫ x, F x = ∫ y in cbox d L, F (cov d L y) := by
  rw [← (measurePreserving_cov (d := d) (L := L)).map_eq, integral_map
    continuous_cov.aemeasurable (by rwa [(measurePreserving_cov (d := d) (L := L)).map_eq])]

theorem measurable_rep : Measurable (rep : Torus d L → Space d) := by
  refine (PiLp.volume_preserving_toLp (Fin d)).measurable.comp
    (Measurable.of_eval fun i => ?_)
  exact measurable_subtypeVal.comp ((AddCircle.measurableEquivIco L _).measurable.comp
    (measurable_pi_apply i))

theorem measurable_boxWave (p : Space d) : Measurable (boxWave L p) := by
  refine Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp ?_))
  exact (continuous_const.inner continuous_id).measurable.comp measurable_rep

/-- `⟪u_p, g⟫` is the Fourier transform of the extension of `g` by zero. -/
theorem inner_boxWave {u : H1 d L} {p : Space d} (hu : (u : Torus d L → ℂ) =ᵐ[volume] boxWave L p)
    (g : H1 d L) : ⟪u, g⟫_ℂ = 𝓕 (ext0 g) ((2 * Real.pi)⁻¹ • p) := by
  have h1 : ⟪u, g⟫_ℂ = ∫ x, conj (boxWave L p x) * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  have h2 : AEStronglyMeasurable (fun x => conj (boxWave L p x) * g x) volume :=
    (Complex.continuous_conj.measurable.comp
      (measurable_boxWave p)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  rw [h1, integral_cov h2, Real.fourier_eq', ← integral_indicator measurableSet_cbox]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ cbox d L
  · simp only [ext0, Set.indicator_of_mem hy, smul_eq_mul]
    rw [boxWave, rep_cov hy, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      inner_smul_right, real_inner_comm]
    congr 2
    push_cast
    field_simp
  · simp only [ext0, Set.indicator_of_notMem hy, smul_zero]

theorem lintegral_comp_smul_two_pi (F : Space d → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ p, F ((2 * Real.pi)⁻¹ • p) = ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ p, F p := by
  have h := Measure.map_addHaar_smul (volume : Measure (Space d))
    (r := (2 * Real.pi)⁻¹) (by positivity)
  rw [← lintegral_map hF (measurable_const_smul _), h, lintegral_smul_measure, finrank_euclideanSpace,
    Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul]

theorem continuous_fourier_ext0 (g : H1 d L) : Continuous (𝓕 (ext0 g)) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) (memLp_one_iff_integrable.1
    (memLp_ext0 ((Lp.memLp g).mono_exponent one_le_two)))

/-- The norm of `g` in terms of its extension by zero. -/
theorem norm_sq_eq_integral_ext0 (g : H1 d L) : ‖g‖ ^ 2 = ∫ y, ‖ext0 g y‖ ^ 2 := by
  have h3 : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    have h4 : ((‖g‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine (by push_cast; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g).symm :
        ((‖g‖ ^ 2 : ℝ) : ℂ) = ⟪g, g⟫_ℂ).trans ?_
      rw [L2.inner_def]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    exact_mod_cast h4
  have h5 : AEStronglyMeasurable (fun x => ‖g x‖ ^ 2) volume :=
    (Lp.aestronglyMeasurable g).norm.pow 2
  rw [h3, integral_cov h5, ← integral_indicator measurableSet_cbox]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ cbox d L
  · simp only [ext0, Set.indicator_of_mem hy]
  · simp [ext0, Set.indicator_of_notMem hy]

theorem integrable_ext0 (g : H1 d L) : Integrable (ext0 g) :=
  memLp_one_iff_integrable.1 (memLp_ext0 ((Lp.memLp g).mono_exponent one_le_two))

/-- `p ↦ ⟪u_p, g⟫` is continuous. -/
theorem continuous_inner_boxWave (u : Space d → H1 d L)
    (hu : ∀ p, (u p : Torus d L → ℂ) =ᵐ[volume] boxWave L p) (g : H1 d L) :
    Continuous fun p => ⟪u p, g⟫_ℂ := by
  simp only [fun p => inner_boxWave (hu p) g]
  exact (continuous_fourier_ext0 g).comp (continuous_const_smul _)

/-- Plancherel's identity: `∫ |⟪u_p, g⟫|² dp = (2π)^d ‖g‖²`. -/
theorem lintegral_inner_boxWave (u : Space d → H1 d L)
    (hu : ∀ p, (u p : Torus d L → ℂ) =ᵐ[volume] boxWave L p) (g : H1 d L) :
    ∫⁻ p, ENNReal.ofReal (‖⟪u p, g⟫_ℂ‖ ^ 2) =
      ENNReal.ofReal ((2 * Real.pi) ^ d) * ENNReal.ofReal (‖g‖ ^ 2) := by
  have h1 := integrable_ext0 g
  have h2 : MemLp (ext0 g) 2 := memLp_ext0 (Lp.memLp g)
  have hc := continuous_fourier_ext0 g
  simp only [fun p => inner_boxWave (hu p) g]
  rw [lintegral_comp_smul_two_pi (fun p => ENNReal.ofReal (‖𝓕 (ext0 g) p‖ ^ 2)) (by fun_prop)]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm
    hc.aestronglyMeasurable).1 (h1.memLp_fourier_two h2)) (.of_forall fun p => by positivity),
    h1.integral_norm_fourier_sq_eq h2, norm_sq_eq_integral_ext0]

end NYMomentum.I

end
