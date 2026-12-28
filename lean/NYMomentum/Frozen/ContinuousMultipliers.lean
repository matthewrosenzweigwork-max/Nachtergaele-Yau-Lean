module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Provider.ContinuousMultipliers

/-!
# `continuous_multipliers`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 865-867.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 3.1 (l. 865-867). Continuous multipliers on the unit torus with strictly positive
inverse temperature are admissible. -/
theorem continuous_multipliers (ζ : Torus d 1 → ℝ) (ξ : Torus d 1 → Space d) (β : Torus d 1 → ℝ)
    (hζ : Continuous ζ) (hξ : Continuous ξ) (hβ : Continuous β) (h : ∀ x, 0 < β x) :
    ∃ βs > 0, ∃ m : Multipliers d 1 βs, m.ζ = ζ ∧ m.ξ = ξ ∧ m.β = β :=
  by exact NYMomentum.Provider.continuous_multipliers ζ ξ β hζ hξ hβ h

end NYMomentum

end
