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
public import NYMomentum.Defs.CcSmoothToCc
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.KinTerm
public import NYMomentum.Defs.Mollifier
public import NYMomentum.Defs.PairTerm
public import NYMomentum.Defs.ThirdTerm
public import NYMomentum.Defs.Word

/-!
# `StaticEquation`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- The equation `K + B + J = 0` of Remark 5.2 for all smooth test functions, with `B` and `J` as
limits `η → 0`. -/
def StaticEquation (θ : Word d → ℂ) (W : Interaction d R) (φ : Mollifier d) : Prop :=
  ∀ f₁ f₂ g₁ g₂ : CcSmooth d, Tendsto (fun η : {η : ℝ // 0 < η} => kinTerm θ f₁ f₂ g₁ g₂
      + (pairTerm θ W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc
          - conj (pairTerm θ W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc))
      + (thirdTerm θ W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc
          - conj (thirdTerm θ W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc)))
    (comap Subtype.val (𝓝 0)) (𝓝 0)

end NYMomentum

end
