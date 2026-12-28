module

public import NYSupplement.Lib.Apply

/-! Proof of `ny_cutoff_weight_fixed`. -/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement.Provider

open NYMomentum

variable {d : ℕ}

/-- Proof of `NYSupplement.ny_cutoff_weight_fixed`: Section 7.3 with the cutoff of NY, p. 20 (l.
2784). -/
theorem ny_cutoff_weight_fixed {R L : ℝ} [Fact (0 < L)] (W : Interaction d R) (Γ : DensityMatrix d L)
    (t : ℝ) (ht : ∀ b > 0, Tendsto (fun M : ℝ =>
      ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop (𝓝 ∞))
    {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (‖1 - ft (nyCutoff g (scaled χ M) M) p‖ * ‖p‖ ^ j) ∂(Γ.evolve W t).momentumMeasure) atTop (𝓝 ∞) ∧
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (|1 - ‖ft (nyCutoff g (scaled χ M) M) p‖ ^ 2| * ‖p‖ ^ j) ∂(Γ.evolve W t).momentumMeasure)
        atTop (𝓝 ∞) :=
  NYSupplement.weight_fixed W Γ t ht hg hχ j hb

end NYSupplement.Provider

end
