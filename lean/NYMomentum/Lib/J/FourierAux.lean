module

public import NYMomentum.Defs.Space
public import Mathlib.Analysis.Fourier.FourierTransform

/-!
# The Fourier integral with the normalization `exp (-i ⟪k, x⟫)`
-/

open MeasureTheory
open scoped InnerProductSpace FourierTransform

public section

namespace NYMomentum.J

variable {d : ℕ}

/-- `∫ exp (-i ⟪k, x⟫) f x = 𝓕 f (k / 2π)`. -/
theorem integral_exp_inner_eq_fourier (f : Space d → ℂ) (k : Space d) :
    ∫ x, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℝ)) * f x = 𝓕 f ((2 * Real.pi)⁻¹ • k) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : -2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • k⟫_ℝ = -⟪k, x⟫_ℝ := by
    rw [inner_smul_right, real_inner_comm]
    field_simp
  change _ = Complex.exp (((-2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • k⟫_ℝ : ℝ) : ℂ) * Complex.I) * f x
  rw [h]
  push_cast
  ring_nf

end NYMomentum.J

end
