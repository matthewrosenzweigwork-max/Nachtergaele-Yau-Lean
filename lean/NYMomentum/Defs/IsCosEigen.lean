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
public import NYMomentum.Defs.Coeff
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.PlaneWave
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus

/-!
# `IsCosEigen`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- `(-½Δ₁ - ½Δ₂ + v cos(2π(x₁ - x₂)/L)) ψ = Eψ`, in Fourier coefficients. -/
def IsCosEigen (v E : ℝ) (ψ : L2 1 L 2) : Prop :=
  ∀ K : Fin 2 → Mode 1, ((∑ j, ‖momentum L (K j)‖ ^ 2 / 2 : ℝ) : ℂ) * coeff ψ K +
    ∫ X, conj (planeWave L K X) *
      (((v : ℂ) * (AddCircle.fourier 1 (X 0 0 - X 1 0) : ℂ).re) * ψ X) = E * coeff ψ K

end NYMomentum

end
