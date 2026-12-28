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
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.MultipliersScale
public import NYMomentum.Defs.MultipliersVariation
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.J.Variation

/-!
# Proof of `variation_tendsto_zero`

The proof of `variation_tendsto_zero`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.variation_tendsto_zero`: Section 6.2, after (6.16) (l. 2103-2105). -/
theorem variation_tendsto_zero {βs : ℝ} (hβ : 0 < βs) (m : Multipliers d 1 βs) (hc : Continuous m.β)
    (R : ℝ) (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hL : Tendsto Ls atTop atTop) :
    Tendsto (fun j => (m.scale (Ls j)).variation R) atTop (𝓝 0) :=
  have _ := hβ
  NYMomentum.J.variation_tendsto_zero m hc R Ls hL

end NYMomentum.Provider

end
