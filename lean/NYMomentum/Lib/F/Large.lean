module

public import NYMomentum.Lib.E.LimitData
public import NYMomentum.Lib.F.Assembly

/-!
# (eq:limtail) for the time-averaged measures

The two halves of the proof of t:large together: every weak limit point has limit data (tex 1417-1719), hence satisfies (eq:limtail)
(tex 1721-1887).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.F

variable {d : ℕ} {R : ℝ}

/-- First assertion of t:large: (eq:limtail) at all limit points of the time-averaged measures. -/
theorem limitsBlowUp_averaged {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)] (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0)
    (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ) (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j)
    (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) :
    LimitsBlowUp fun j => (Γ j).averagedMeasure W (t₀ j) (τ j) :=
  limitsBlowUp_averaged_of_limitData Ls W Γ t₀ τ hd hW fun s ν _ φ hs hw =>
    E.nonempty_limitData hd W Ls hL Γ t₀ τ hτ h φ s hs ν hw

end NYMomentum.F

end
