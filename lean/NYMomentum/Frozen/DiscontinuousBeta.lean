module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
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
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsNegExp
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.LocalK
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.MultipliersScale
public import NYMomentum.Defs.Rep
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.IsSelfAdjointLocalK
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Provider.DiscontinuousBeta

/-!
# `discontinuous_beta`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2380-2420.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- Section 6.2, discontinuous inverse temperature (l. 2380-2420). If `d ≥ 2` and `W` takes a
negative value, there are piecewise constant inverse temperatures, bounded below by one, for which
the partition function is infinite for every `L > 2R`. -/
theorem discontinuous_beta (hd : 2 ≤ d) (W : Interaction d R) (hneg : ∃ x, W.toFun x < 0) :
    ∃ (m : Multipliers d 1 1) (i : Fin d) (q : ℕ), 2 ≤ q ∧ m.ζ = 0 ∧ m.ξ = 0 ∧
      (∀ x, m.β x = if (rep x).ofLp i < 0 then 1 else (q : ℝ) ^ 2) ∧ ∀ (L : ℝ) [Fact (0 < L)], 2 * R < L →
      ∀ B : ∀ n, sector d L n →L[ℂ] sector d L n,
        (∀ n, IsNegExp (localK W (m.scale L) n) (isSelfAdjoint_localK one_pos W _ n) (B n)) →
        ∑' n, (B n).positiveTrace = ∞ :=
  by exact NYMomentum.Provider.discontinuous_beta hd W hneg

end NYMomentum

end
