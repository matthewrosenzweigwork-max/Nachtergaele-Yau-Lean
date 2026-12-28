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
public import NYSupplement.Provider.NyCutoffWeight

/-!
# `ny_cutoff_weight`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- Section 7.3 with the cutoff of NY, p. 20 (l. 2771-2783). `cutoff_weight` for `φ_M` built from
one profile, `ĥ_M(p) = χ(p/M)`; the bound on `φ̂_M` is proved, not assumed. -/
theorem ny_cutoff_weight {R : ℝ} (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0)
    (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ)
    (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j) (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j))
    (s : ℕ → ℕ) (hs : StrictMono s) (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (hw : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p
      ∂(Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j))) atTop (𝓝 (∫ p, f p ∂ν)))
    {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (‖1 - ft (nyCutoff g (scaled χ M) M) p‖ * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) ∧
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (|1 - ‖ft (nyCutoff g (scaled χ M) M) p‖ ^ 2| * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) :=
  by exact NYSupplement.Provider.ny_cutoff_weight Ls hd W hW hL Γ t₀ τ hτ h s hs ν hw hg hχ j hb

end NYSupplement

end
