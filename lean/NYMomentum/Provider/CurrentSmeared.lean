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
public import NYMomentum.Defs.KineticCurrent
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.LapField
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.Occupation
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Lib.N.Current

/-!
# Proof of `current_smeared`

The proof of `current_smeared`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Proof of `NYMomentum.current_smeared`: Section 7.3 (l. 2786-2796). -/
theorem current_smeared (S : Finset (Mode d)) (w : Mode d → ℂ) (i : Fin d) :
    ∫ x : Torus d L, (gradField L S w i x).adjoint ∘L lapField L S w x =
      ∑ k ∈ S, (Complex.I * ((‖w k‖ ^ 2 * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 : ℝ) : ℂ)) •
        occupation L k ∧
    ∫ x : Torus d L, kineticCurrent L S w i x =
      ∑ k ∈ S, ((1 / 2 * ‖w k‖ ^ 2 * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 : ℝ) : ℂ) •
        occupation L k :=
  ⟨N.integral_grad_lap S w i, N.integral_kineticCurrent S w i⟩

end NYMomentum.Provider

end
