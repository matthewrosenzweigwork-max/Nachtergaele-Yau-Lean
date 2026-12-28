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
public import NYMomentum.Provider.VariationTendstoZero

/-!
# `variation_tendsto_zero`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2103-2105.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- Section 6.2, after (6.16) (l. 2103-2105). For continuous `β₀` the variation (6.16) tends to
zero. -/
theorem variation_tendsto_zero {βs : ℝ} (hβ : 0 < βs) (m : Multipliers d 1 βs) (hc : Continuous m.β)
    (R : ℝ) (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hL : Tendsto Ls atTop atTop) :
    Tendsto (fun j => (m.scale (Ls j)).variation R) atTop (𝓝 0) :=
  by exact NYMomentum.Provider.variation_tendsto_zero hβ m hc R Ls hL

end NYMomentum

end
