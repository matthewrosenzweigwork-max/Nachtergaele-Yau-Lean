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
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.GradField
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.LapField
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.SectorClosed

/-!
# `kineticCurrent`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The kinetic part `-(i/4)(∇a^* Δa - Δa^* ∇a)(x)` of the energy current, `i`-th component, over
the modes in `S`. -/
def kineticCurrent (L : ℝ) [Fact (0 < L)] (S : Finset (Mode d)) (w : Mode d → ℂ) (i : Fin d)
    (x : Torus d L) : Fock d L →L[ℂ] Fock d L :=
  (-Complex.I / 4) • ((gradField L S w i x).adjoint ∘L lapField L S w x -
    (lapField L S w x).adjoint ∘L gradField L S w i x)

end NYMomentum

end
