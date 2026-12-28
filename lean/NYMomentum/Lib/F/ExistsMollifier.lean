module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import NYMomentum.Defs.Mollifier

/-!
# Existence of a mollifier
-/

open MeasureTheory

public section

namespace NYMomentum.F

variable {d : ℕ}

/-- There is a nonnegative, even, smooth, compactly supported function of integral one. -/
theorem nonempty_mollifier (d : ℕ) : Nonempty (Mollifier d) := by
  let f : ContDiffBump (0 : Space d) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, fun x => f.nonneg_normed x,
    fun x => f.normed_neg x, f.integral_normed⟩⟩

end NYMomentum.F

end
