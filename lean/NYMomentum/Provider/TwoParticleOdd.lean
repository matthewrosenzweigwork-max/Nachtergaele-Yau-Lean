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
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Rel
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.J.Relative

/-!
# Proof of `two_particle_odd`

The proof of `two_particle_odd`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.two_particle_odd`: Section 1.4 (l. 553-555). -/
theorem two_particle_odd (ψ : sector d L 2) :
    (∀ᵐ X : Config d L 2,
      ((ψ : L2 d L 2) : Config d L 2 → ℂ) ![X 1, X 0] =
        -((ψ : L2 d L 2) : Config d L 2 → ℂ) X) ∧
    ∀ᵐ c : Torus d L,
      LocallyIntegrable (fun r : Space d => ((ψ : L2 d L 2) : Config d L 2 → ℂ) (rel L c r)) ∧
      (∀ᵐ r : Space d, ((ψ : L2 d L 2) : Config d L 2 → ℂ) (rel L c (-r)) =
        -((ψ : L2 d L 2) : Config d L 2 → ℂ) (rel L c r)) ∧
      ∀ ρ : ℝ, ∫ r in Metric.ball (0 : Space d) ρ,
        ((ψ : L2 d L 2) : Config d L 2 → ℂ) (rel L c r) = 0 :=
  NYMomentum.J.two_particle_odd ψ

end NYMomentum.Provider

end
