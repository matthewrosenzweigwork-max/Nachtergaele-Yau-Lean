module

public import NYMomentum.Lib.G.WeakEquation

/-!
# `weak_equation_all_tests` with the binders of the statement (tex 895-898)

The proof in `NYMomentum.Lib.G.WeakEquation` takes the data as implicit arguments and the hypotheses as automatic
arguments; the statement with the explicit binders is kept here.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- (895-898) the weak equation holds against test functions that need not be antisymmetric. -/
theorem weak_equation_all_tests {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) (ψ g : sector d L n) (h : (ψ, g) ∈ (localK W m n).graph)
    (Dψ) (hD : IsMomentum (ψ : L2 d L n) Dψ) (χ : L2 d L n) (Dχ) (hχ : IsMomentum χ Dχ) :
    localForm W m χ (ψ : L2 d L n) Dχ Dψ = ⟪χ, (g : L2 d L n)⟫_ℂ :=
  weakEquation hβ W m ψ g h Dψ hD χ Dχ hχ

end NYMomentum.G

end
