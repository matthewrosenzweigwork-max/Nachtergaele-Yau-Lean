module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convolution
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixAveragedMeasure
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Defs.DensityMatrixTail
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Defs.KineticCurrent
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.TightDense
public import NYSupplement.Defs.Ft
public import NYSupplement.Defs.FtInv
public import NYSupplement.Defs.Dilate
public import NYSupplement.Defs.IsSeed
public import NYSupplement.Defs.IsMomentumCutoff
public import NYSupplement.Defs.NyCutoff
public import NYSupplement.Defs.Scaled
public import NYSupplement.Defs.SeedMoment
public import NYSupplement.Provider.NyCurrentError

/-!
# `ny_current_error`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- Section 7.3 with the cutoff of NY, p. 20 (l. 2797-2804). `current_error` for the same cutoff.
The threshold for `M` depends only on `g` and `χ`; for real even `g`, `χ` and symmetric occupations
the error vanishes. -/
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
  by exact NYSupplement.Provider.ny_current_error hg hχ

end NYSupplement

end
