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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixM
public import NYMomentum.Defs.FreeInteraction
public import NYMomentum.Defs.IsLocalGibbs
public import NYMomentum.Defs.Lift1
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.MultipliersScale
public import NYMomentum.Defs.Space
public import NYMomentum.Provider.PFreeAnalytic

/-!
# `p_free_analytic`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2511-2512.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Proposition 7.1(ii), smooth multipliers (l. 2512-2513). Under the same assumption, smooth
multipliers are real analytic. -/
theorem p_free_analytic (hd : 1 ≤ d) {βs : ℝ} (hβ : 0 < βs) (m : Multipliers d 1 βs)
    (Γ : DensityMatrix d L) (hΓ : IsLocalGibbs hβ (freeInteraction d) (m.scale L) Γ) {a t : ℝ}
    (ha : 0 < a) (hM : (Γ.evolve (freeInteraction d) t).M a < ∞)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift1 m.ζ) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift1 m.ξ) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift1 m.β)) :
    AnalyticOnNhd ℝ (lift1 m.ζ) Set.univ ∧ AnalyticOnNhd ℝ (lift1 m.ξ) Set.univ ∧
      AnalyticOnNhd ℝ (lift1 m.β) Set.univ :=
  by exact NYMomentum.Provider.p_free_analytic hd hβ m Γ hΓ ha hM hs

end NYMomentum

end
