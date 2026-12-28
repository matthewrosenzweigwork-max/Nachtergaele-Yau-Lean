module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.CutBlowUp
public import NYMomentum.Defs.Decomposition
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixAveragedMeasure
public import NYMomentum.Defs.DensityMatrixDensity
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixKineticDensity
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsLocalGibbs
public import NYMomentum.Defs.IteratedBlowUp
public import NYMomentum.Defs.LimitsBlowUp
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.MultipliersScale
public import NYMomentum.Defs.MultipliersVariation
public import NYMomentum.Defs.Space
public import NYMomentum.Provider.Weak

/-!
# `weak`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2108-2123, 2459-2470.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- Proposition 6.2 and Corollary 6.4 (l. 2108-2123, 2459-2470, 2670-2673). Local Gibbs states with
multipliers `(ζ₀, ξ₀, β₀)(x/L)`: if the variation (6.16) is eventually below some `ε_*`, or `W ≥ 0`,
then for large `L` the state exists and satisfies (6.17), its initial and its time-averaged momentum
measures satisfy (5.3) and (5.4), and the last two conclusions are Corollary 6.4: (6.41) at time
zero, and failure of (1.18) with constants independent of `K`. For constant multipliers, (6.41) at
time zero is the last statement of Example 7.2. `ε_*` depends only on `W`, its decomposition, `R`,
`d`, `β_*`. -/
theorem weak (hd : 1 ≤ d) (W : Interaction d R) (D : Decomposition W) {βs : ℝ} (hβ : 0 < βs) :
    ∃ εs > 0, ∀ (m : Multipliers d 1 βs) (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)],
      Tendsto Ls atTop atTop →
      (limsup (fun j => (m.scale (Ls j)).variation R) atTop < ENNReal.ofReal εs ∨
        ∀ x, 0 ≤ W.toFun x) →
      (∀ᶠ j in atTop, ∃ Γ, IsLocalGibbs hβ W (m.scale (Ls j)) Γ) ∧
      ∀ Γ : ∀ j, DensityMatrix d (Ls j),
        (∀ᶠ j in atTop, IsLocalGibbs hβ W (m.scale (Ls j)) (Γ j)) →
        (∃ c C : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ENNReal.ofReal c ≤ (Γ j).density ∧
          (Γ j).density ≤ ENNReal.ofReal C ∧
          ∀ t, ((Γ j).evolve W t).kineticDensity ≤ ENNReal.ofReal C) ∧
        (LimitsBlowUp (fun j => (Γ j).momentumMeasure) ∧
          CutBlowUp (fun j => (Γ j).momentumMeasure)) ∧
        (∀ t₀ τ : ℕ → ℝ, (∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j) →
          LimitsBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) ∧
          CutBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j))) ∧
        IteratedBlowUp (fun j => (Γ j).momentumMeasure) ∧
        ∀ T₀ > 0, ¬ ∃ c > 0, ∃ C : ℝ, ∀ K > 0,
          limsup (fun j => ⨆ t ∈ Set.Icc 0 (T₀ * Ls j), ∫⁻ p in {p | ‖p‖ ≤ K},
            ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂((Γ j).evolve W t).momentumMeasure) atTop
              ≤ ENNReal.ofReal C :=
  by exact NYMomentum.Provider.weak hd W D hβ

end NYMomentum

end
