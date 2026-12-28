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
public import NYMomentum.Defs.InteractionMulAt
public import NYMomentum.Defs.Mollifier
public import NYMomentum.Defs.MollifierAt
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Word

/-!
# `thirdTerm`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- The interaction of the two particles with a third one at `z` in the static equation, see (5.23);
mollified at scale `η`. -/
def thirdTerm (θ : Word d → ℂ) (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : Cc d) : ℂ :=
  ∫ z : Space d,
    (θ [(true, φ.at η z), (true, g₁), (true, g₂), (false, f₂), (false, W.mulAt z f₁),
        (false, φ.at η z)] +
     θ [(true, φ.at η z), (true, g₁), (true, g₂), (false, W.mulAt z f₂), (false, f₁),
        (false, φ.at η z)])

end NYMomentum

end
