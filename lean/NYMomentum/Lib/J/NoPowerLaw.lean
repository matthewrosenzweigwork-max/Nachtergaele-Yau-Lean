module

public import NYMomentum.Defs.Interaction
public import NYMomentum.Lib.J.FourierAux
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# No power law lower bound for a smooth compactly supported potential

(516-517). The Fourier transform of a smooth compactly supported function is a Schwartz function,
hence decays faster than every power.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace FourierTransform SchwartzMap ContDiff

public section

namespace NYMomentum.J

variable {d : ℕ} {R : ℝ}

/-- (516-517): no power law lower bound. -/
theorem no_power_law (hd : 1 ≤ d) (W : Interaction d R)
    (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W.toFun) :
    ¬ ∃ A > 0, ∃ l : ℝ, ∀ᶠ k : Space d in Filter.cocompact (Space d), A ≤ ‖k‖ ^ l *
      ‖∫ x, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℝ)) * (W.toFun x : ℂ)‖ := by
  rintro ⟨A, hA, l, h⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hs : HasCompactSupport fun x => (W.toFun x : ℂ) := by
    have h0 : HasCompactSupport W.toFun :=
      (isCompact_closedBall (0 : Space d) R).of_isClosed_subset (isClosed_tsupport _) W.support'
    exact h0.comp_left Complex.ofReal_zero
  have hc : ContDiff ℝ ∞ fun x => (W.toFun x : ℂ) :=
    (Complex.ofRealCLM.contDiff (n := ∞)).comp hW
  set g : 𝓢(Space d, ℂ) := hs.toSchwartzMap hc with hg
  obtain ⟨N, hN⟩ := exists_nat_gt l
  obtain ⟨C, hC, hdec⟩ := (𝓕 g).decay N 0
  have ht : Tendsto (fun k : Space d => C * (2 * Real.pi) ^ N * ‖k‖ ^ (-((N : ℝ) - l)))
      (cocompact (Space d)) (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (sub_pos.2 hN)).comp
      (tendsto_norm_cocompact_atTop (E := Space d))
    simpa using h1.const_mul (C * (2 * Real.pi) ^ N)
  have h2 := (tendsto_norm_cocompact_atTop (E := Space d)).eventually_gt_atTop 0
  obtain ⟨k, ⟨hk, hk0⟩, hk1⟩ := ((h.and h2).and (ht.eventually_lt_const hA)).exists
  have h3 : ‖∫ x, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℝ)) * (W.toFun x : ℂ)‖ =
      ‖(𝓕 g) ((2 * Real.pi)⁻¹ • k)‖ := by
    rw [integral_exp_inner_eq_fourier]
    rfl
  have h4 := hdec ((2 * Real.pi)⁻¹ • k)
  have hn : ‖(2 * Real.pi)⁻¹ • k‖ = (2 * Real.pi)⁻¹ * ‖k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [norm_iteratedFDeriv_zero, hn, mul_pow, inv_pow] at h4
  have h5 : ‖(𝓕 g) ((2 * Real.pi)⁻¹ • k)‖ ≤ C * (2 * Real.pi) ^ N / ‖k‖ ^ N := by
    have hp : 0 < (2 * Real.pi) ^ N := by positivity
    have hq : 0 < ‖k‖ ^ N := pow_pos hk0 N
    rw [le_div_iff₀ hq]
    rw [mul_assoc, inv_mul_le_iff₀ hp] at h4
    linarith
  have h6 : C * (2 * Real.pi) ^ N * ‖k‖ ^ (-((N : ℝ) - l)) =
      ‖k‖ ^ l * (C * (2 * Real.pi) ^ N / ‖k‖ ^ N) := by
    rw [neg_sub, Real.rpow_sub hk0, Real.rpow_natCast]
    ring
  have h7 : A ≤ C * (2 * Real.pi) ^ N * ‖k‖ ^ (-((N : ℝ) - l)) := by
    rw [h6]
    refine hk.trans ?_
    rw [h3]
    exact mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hk0.le _)
  linarith

end NYMomentum.J

end
