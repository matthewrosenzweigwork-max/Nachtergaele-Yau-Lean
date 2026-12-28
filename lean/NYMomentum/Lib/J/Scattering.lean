module

public import NYMomentum.Lib.J.Analytic
public import NYMomentum.Lib.J.FourierAux
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Scattering tails have no exponential moment

(538-549).
-/

open MeasureTheory Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace

public section

namespace NYMomentum.J

/-- `‖p‖⁴ exp (-a ‖p‖ / 2)` is integrable on `ℝ³`. -/
theorem integrable_norm_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    Integrable fun p : Space 3 => ‖p‖ ^ 4 * Real.exp (-(a / 2 * ‖p‖)) := by
  set K : ℝ := max 1 (16 / a) with hK
  have h1 : Integrable fun p : Space 3 => K ^ 8 * (1 + ‖p‖) ^ (-(4 : ℝ)) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  refine h1.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  have hp := norm_nonneg p
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKa : 1 ≤ K * (a / 16) := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 (16 / a)) (by positivity : 0 ≤ a / 16)
    have e : 16 / a * (a / 16) = 1 := by field_simp
    rwa [e] at h
  have h2 : 1 + ‖p‖ ≤ K * Real.exp (a / 16 * ‖p‖) := by
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / 16 * ‖p‖))
      (zero_le_one.trans hK1)
    have h4 := mul_le_mul_of_nonneg_right hKa hp
    linarith
  have h5 : (1 + ‖p‖) ^ 8 ≤ K ^ 8 * Real.exp (a / 2 * ‖p‖) := by
    refine (pow_le_pow_left₀ (by positivity) h2 8).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have h6 : ‖p‖ ^ 4 * (1 + ‖p‖) ^ 4 ≤ (1 + ‖p‖) ^ 8 := by
    have : ‖p‖ ^ 4 ≤ (1 + ‖p‖) ^ 4 := pow_le_pow_left₀ hp (by linarith) 4
    calc ‖p‖ ^ 4 * (1 + ‖p‖) ^ 4 ≤ (1 + ‖p‖) ^ 4 * (1 + ‖p‖) ^ 4 := by gcongr
      _ = (1 + ‖p‖) ^ 8 := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.exp_neg,
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  exact h6.trans h5

/-- (538-549): a scattering tail `A |p|⁻⁴ |f̂|²` with `f ≠ 0` compactly supported has no finite
exponential moment. -/
theorem scattering_tail (f : Lp ℂ 2 (volume : Measure (Space 3))) (hf : f ≠ 0) {ρ : ℝ}
    (hs : ∀ᵐ x : Space 3, ρ < ‖x‖ → f x = 0) (ν : Space 3 → ℝ) {A P : ℝ}
    (hA : 0 < A)
    (h : ∀ p, P < ‖p‖ →
      ν p = A * ‖p‖⁻¹ ^ 4 * ‖∫ x, Complex.exp (-Complex.I * (⟪p, x⟫_ℝ : ℝ)) * f x‖ ^ 2)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ p in {p : Space 3 | P < ‖p‖}, ENNReal.ofReal (Real.exp (a * ‖p‖) * ν p) = ∞ := by
  by_contra hfin
  set g : Space 3 → ℂ := (f : Space 3 → ℂ) with hg
  have hgi : Integrable g := by
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Space 3) ρ)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    have h1 : IntegrableOn g (Metric.closedBall 0 ρ) :=
      ((Lp.memLp f).restrict _).integrable one_le_two
    refine (h1.integrable_indicator Metric.isClosed_closedBall.measurableSet).congr ?_
    filter_upwards [hs] with x hx
    by_cases hm : x ∈ Metric.closedBall (0 : Space 3) ρ
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      rw [mem_closedBall_zero_iff, not_le] at hm
      exact (hx hm).symm
  set fh : Space 3 → ℂ := fun p => ∫ x, Complex.exp (-Complex.I * (⟪p, x⟫_ℝ : ℝ)) * g x with hfh
  have hfe : ∀ p, fh p = 𝓕 g ((2 * Real.pi)⁻¹ • p) := fun p => integral_exp_inner_eq_fourier g p
  have hFc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (by exact continuous_inner) hgi
  have hfhc : Continuous fh := by
    rw [show fh = fun p => 𝓕 g ((2 * Real.pi)⁻¹ • p) from funext hfe]
    exact hFc.comp (continuous_const_smul _)
  have hfhb : ∀ p, ‖fh p‖ ≤ ∫ x, ‖g x‖ := by
    intro p
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
    have e : -Complex.I * (⟪p, x⟫_ℝ : ℝ) = ((-⟪p, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    simp only [norm_mul, e, Complex.norm_exp_ofReal_mul_I, one_mul]
  set S : Set (Space 3) := {p | P < ‖p‖} with hS
  have hSm : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  set w : Space 3 → ℝ := fun p => Real.exp (a * ‖p‖) * (A * ‖p‖⁻¹ ^ 4 * ‖fh p‖ ^ 2) with hw
  have hwm : Measurable w :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_norm)).mul
      ((measurable_const.mul (measurable_norm.inv.pow_const 4)).mul
        (hfhc.norm.measurable.pow_const 2))
  have hwi : IntegrableOn w S := by
    refine (lintegral_ofReal_ne_top_iff_integrable hwm.aestronglyMeasurable
      (ae_of_all _ fun p => by positivity)).1 ?_
    have e : ∫⁻ p in S, ENNReal.ofReal (w p) =
        ∫⁻ p in S, ENNReal.ofReal (Real.exp (a * ‖p‖) * ν p) :=
      setLIntegral_congr_fun hSm fun p hp => by simp only [hw, h p hp, hfh, hg]
    rw [e]
    exact hfin
  have hGi : Integrable fun p => Real.exp (a / 4 * ‖p‖) * ‖fh p‖ := by
    set M : ℝ := max P 1 with hM
    have hGc : Continuous fun p => Real.exp (a / 4 * ‖p‖) * ‖fh p‖ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).mul hfhc.norm
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall (0 : Space 3) M)]
    refine (hGc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).union ?_
    have hsub : (Metric.closedBall (0 : Space 3) M)ᶜ ⊆ S := by
      intro p hp
      rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hp
      exact (le_max_left _ _).trans_lt hp
    have hb : IntegrableOn (fun p : Space 3 =>
        w p / (2 * A) + ‖p‖ ^ 4 * Real.exp (-(a / 2 * ‖p‖)) / 2)
        (Metric.closedBall (0 : Space 3) M)ᶜ :=
      ((hwi.mono_set hsub).div_const _).add
        ((integrable_norm_pow_mul_exp_neg ha).div_const _).integrableOn
    refine hb.mono' hGc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet.compl).2
      (ae_of_all _ fun p hp => ?_)
    rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hp
    have hp0 : 0 < ‖p‖ := one_pos.trans ((le_max_right _ _).trans_lt hp)
    set X : ℝ := Real.exp (a / 2 * ‖p‖) * ‖p‖⁻¹ ^ 2 * ‖fh p‖ with hX
    set Y : ℝ := ‖p‖ ^ 2 * Real.exp (-(a / 4 * ‖p‖)) with hY
    have hXY : X * Y = Real.exp (a / 4 * ‖p‖) * ‖fh p‖ := by
      have e : Real.exp (a / 4 * ‖p‖) =
          Real.exp (a / 2 * ‖p‖) * Real.exp (-(a / 4 * ‖p‖)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have e2 : ‖p‖⁻¹ ^ 2 * ‖p‖ ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hp0.ne', one_pow]
      rw [hX, hY, e]
      linear_combination
        (Real.exp (a / 2 * ‖p‖) * ‖fh p‖ * Real.exp (-(a / 4 * ‖p‖))) * e2
    have hX2 : X ^ 2 = w p / A := by
      have e : Real.exp (a / 2 * ‖p‖) ^ 2 = Real.exp (a * ‖p‖) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [eq_div_iff hA.ne', hX, mul_pow, mul_pow, e, hw]
      ring
    have hY2 : Y ^ 2 = ‖p‖ ^ 4 * Real.exp (-(a / 2 * ‖p‖)) := by
      have e : Real.exp (-(a / 4 * ‖p‖)) ^ 2 = Real.exp (-(a / 2 * ‖p‖)) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [hY, mul_pow, e]
      ring
    rw [Real.norm_of_nonneg (by positivity), ← hXY, ← hY2]
    have h2 := two_mul_le_add_sq X Y
    have e : w p / (2 * A) = X ^ 2 / 2 := by
      rw [hX2]
      ring
    rw [e]
    linarith
  set c : ℝ := a / 4 * (2 * Real.pi) with hc
  have hc0 : 0 < c := by
    have := Real.pi_pos
    positivity
  have hqi : Integrable fun q => Real.exp (c * ‖q‖) * ‖𝓕 g q‖ := by
    have h2 := hGi.comp_smul (R := 2 * Real.pi) (by positivity)
    refine h2.congr (ae_of_all _ fun q => ?_)
    change Real.exp (a / 4 * ‖(2 * Real.pi) • q‖) * ‖fh ((2 * Real.pi) • q)‖ = _
    rw [hfe, inv_smul_smul₀ (by positivity : (2 * Real.pi) ≠ 0), norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), hc]
    ring_nf
  have h0 := ae_eq_zero_of_fourier_exp_decay (by norm_num : 1 ≤ 3) hgi hs hc0 hqi
  exact hf ((Lp.eq_zero_iff_ae_eq_zero).2 h0)

end NYMomentum.J

end
