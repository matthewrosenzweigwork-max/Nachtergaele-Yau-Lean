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
public import NYMomentum.Lib.L.Average

/-!
# Proof of `tight_of_kinetic`

The proof of `tight_of_kinetic`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)]

/-- Proof of `NYMomentum.tight_of_kinetic`: Section 5 (l. 1386-1387). -/
theorem tight_of_kinetic (Γ : ∀ j, DensityMatrix d (Ls j)) (W : Interaction d R) (t₀ τ : ℕ → ℝ)
    (C : ℝ)
    (h : ∀ j, ∫⁻ p, ENNReal.ofReal (‖p‖ ^ 2 / 2) ∂(Γ j).averagedMeasure W (t₀ j) (τ j) ≤
      ENNReal.ofReal C) :
    IsTightMeasureSet (Set.range fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) :=
  L.isTight_of_kinetic _ C h

end NYMomentum.Provider

end
