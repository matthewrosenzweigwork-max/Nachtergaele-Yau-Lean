module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import NYMomentum.Defs.IsAnalytic
public import NYMomentum.Defs.Test

/-!
# Multiplication of test functions by analytic functions
-/

public section

namespace NYMomentum.D

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

omit [Fact (0 < L)] in
/-- The product of an analytic function and a smooth function is smooth. -/
theorem mul_mem_test_of_analytic {D φ : Config d L n → ℂ} (hD : IsAnalytic D)
    (h : φ ∈ Test d L n) : D * φ ∈ Test d L n := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift D) :=
    contDiff_iff_contDiffAt.2 fun x => (hD x (Set.mem_univ x)).contDiffAt
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift φ) := h
  change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift (D * φ))
  exact h1.mul h2

end NYMomentum.D

end
