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
public import NYMomentum.Defs.Cc
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Space

/-!
# `Interaction.mulAt`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- The function `x ↦ W(x - z) f(x)`. -/
def Interaction.mulAt (W : Interaction d R) (z : Space d) (f : Cc d) : Cc d :=
  ⟨fun x => (W.toFun (x - z) : ℂ) * f.1 x,
    (Complex.continuous_ofReal.comp (W.continuous'.comp (continuous_id.sub continuous_const))).mul f.2.1,
    f.2.2.mul_left⟩

end NYMomentum

end
