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
public import NYSupplement.Provider.NyCutoffWeightFixed

/-!
# `ny_cutoff_weight_fixed`

Source: arXiv:math-ph/0209027v2, p. 20.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- Section 7.3 with the cutoff of NY, p. 20 (l. 2784). `cutoff_weight_fixed` for the same cutoff.
-/
theorem ny_cutoff_weight_fixed {R L : ℝ} [Fact (0 < L)] (W : Interaction d R) (Γ : DensityMatrix d L)
    (t : ℝ) (ht : ∀ b > 0, Tendsto (fun M : ℝ =>
      ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop (𝓝 ∞))
    {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (‖1 - ft (nyCutoff g (scaled χ M) M) p‖ * ‖p‖ ^ j) ∂(Γ.evolve W t).momentumMeasure) atTop (𝓝 ∞) ∧
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (|1 - ‖ft (nyCutoff g (scaled χ M) M) p‖ ^ 2| * ‖p‖ ^ j) ∂(Γ.evolve W t).momentumMeasure)
        atTop (𝓝 ∞) :=
  by exact NYSupplement.Provider.ny_cutoff_weight_fixed W Γ t ht hg hχ j hb

end NYSupplement

end
