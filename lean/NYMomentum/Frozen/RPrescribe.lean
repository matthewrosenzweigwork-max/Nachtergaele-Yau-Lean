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
public import NYMomentum.Defs.DensityMatrixProb
public import NYMomentum.Defs.Interaction
public import NYMomentum.Provider.RPrescribe

/-!
# `r_prescribe`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 805-813.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Remark 2.3 (l. 805-813). For every time `t` and every `n` there is an `n`-particle state all of
whose exponential moments are finite at the time `t`. -/
theorem r_prescribe (hd : 1 ≤ d) (W : Interaction d R) (n : ℕ) (t : ℝ) :
    ∃ Γ : DensityMatrix d L, Γ.prob {n} = 1 ∧ ∀ a > 0, (Γ.evolve W t).M a < ∞ :=
  by exact NYMomentum.Provider.r_prescribe hd W n t

end NYMomentum

end
