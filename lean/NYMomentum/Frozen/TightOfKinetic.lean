module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixAveragedMeasure
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Space
public import NYMomentum.Provider.TightOfKinetic

/-!
# `tight_of_kinetic`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 1386-1387.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- Section 5 (l. 1386-1387). A uniform bound on the time average of the kinetic energy per unit
volume gives tightness. -/
theorem tight_of_kinetic (Γ : ∀ j, DensityMatrix d (Ls j)) (W : Interaction d R) (t₀ τ : ℕ → ℝ)
    (C : ℝ)
    (h : ∀ j, ∫⁻ p, ENNReal.ofReal (‖p‖ ^ 2 / 2) ∂(Γ j).averagedMeasure W (t₀ j) (τ j) ≤
      ENNReal.ofReal C) :
    IsTightMeasureSet (Set.range fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) :=
  by exact NYMomentum.Provider.tight_of_kinetic Γ W t₀ τ C h

end NYMomentum

end
