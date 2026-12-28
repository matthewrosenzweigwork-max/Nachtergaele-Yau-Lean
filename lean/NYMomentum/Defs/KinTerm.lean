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
public import NYMomentum.Defs.CcSmooth
public import NYMomentum.Defs.CcSmoothLap
public import NYMomentum.Defs.CcSmoothToCc
public import NYMomentum.Defs.PairFn
public import NYMomentum.Defs.Word

/-!
# `kinTerm`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- The kinetic term `K_θ` of the static equation. -/
def kinTerm (θ : Word d → ℂ) (f₁ f₂ g₁ g₂ : CcSmooth d) : ℂ :=
  (1 / 2 : ℂ) * (-pairFn θ f₁.lap f₂.toCc g₁.toCc g₂.toCc - pairFn θ f₁.toCc f₂.lap g₁.toCc g₂.toCc
    + pairFn θ f₁.toCc f₂.toCc g₁.lap g₂.toCc + pairFn θ f₁.toCc f₂.toCc g₁.toCc g₂.lap)

end NYMomentum

end
