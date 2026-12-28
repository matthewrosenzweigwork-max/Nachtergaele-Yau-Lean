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
public import NYMomentum.Defs.ExpNormSq
public import NYMomentum.Defs.HamiltonianN
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Standing
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.G.TwoParticle

/-!
# Proof of `two_particle_eigenfunction`

The proof of `two_particle_eigenfunction`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.two_particle_eigenfunction`: Sections 1.5 and 2 (l. 566-572, 683-695). -/
theorem two_particle_eigenfunction (W : Interaction d R) (hW : Standing W L) {a : ℝ} (ha : 0 < a)
    (E : ℝ) (ψ : sector d L 2) (h0 : ψ ≠ 0) (h : (ψ, (E : ℂ) • ψ) ∈ (hamiltonianN W L 2).graph) :
    expNormSq a (ψ : L2 d L 2) = ∞ :=
  G.expNormSq_eigenfunction W hW le_rfl ha E ψ h0 h

end NYMomentum.Provider

end
