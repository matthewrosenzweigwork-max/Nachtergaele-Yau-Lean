module

public import NYSupplement.Lib.Apply

/-! Proof of `ny_current_error`. -/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement.Provider

open NYMomentum

variable {d : ℕ}

/-- Proof of `NYSupplement.ny_current_error`: Section 7.3 with the cutoff of NY, p. 20 (l.
2797-2804). -/
theorem ny_current_error {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) :
    ∃ M₀ > 0, ∀ M ≥ M₀, ∀ (L : ℝ) [Fact (0 < L)] (Γ : DensityMatrix d L) (i : Fin d),
      ∑' k : Mode d, ENNReal.ofReal (‖momentum L k‖ ^ 3 * Γ.N k) < ∞ →
      (Summable fun k : Mode d =>
        (1 - ‖ft (nyCutoff g (scaled χ M) M) (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k) ∧
      Tendsto (fun S : Finset (Mode d) => ((L ^ d)⁻¹ : ℂ) * ∫ x : Torus d L, ContinuousLinearMap.trace
          (Γ.op ∘L (kineticCurrent L S 1 i x -
            kineticCurrent L S (fun k => ft (nyCutoff g (scaled χ M) M) (momentum L k)) i x)))
        atTop (𝓝 ((1 / 2 * (L ^ d)⁻¹ * ∑' k : Mode d,
          (1 - ‖ft (nyCutoff g (scaled χ M) M) (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k : ℝ) : ℂ)) ∧
      ((∀ k, Γ.N (-k) = Γ.N k) → (∀ x, (g x).im = 0 ∧ g (-x) = g x) → (∀ p, (χ p).im = 0 ∧ χ (-p) = χ p) →
        ∑' k : Mode d,
          (1 - ‖ft (nyCutoff g (scaled χ M) M) (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k = 0) :=
  NYSupplement.error hg hχ

end NYSupplement.Provider

end
