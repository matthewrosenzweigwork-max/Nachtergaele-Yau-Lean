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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixProb
public import NYMomentum.Defs.DensityMatrixTail
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Standing
public import NYMomentum.Lib.H.TimeTwo
public import NYMomentum.Lib.H.TwoPoint

/-!
# Proof of `time_ii_stationary`

The proof of `time_ii_stationary`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Proof of `NYMomentum.time_ii_stationary`: Theorem 1.3(ii), stationary states (l. 362-364). -/
theorem time_ii_stationary (W : Interaction d R) (hW : Standing W L) (Γ : DensityMatrix d L)
    (hs : ∀ t, Γ.evolve W t = Γ) (h2 : 0 < Γ.prob {n | 2 ≤ n}) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * Γ.tail M) atTop (𝓝 ∞) :=
  H.time_ii_stationary_of_two W Γ hs h2 (fun _ hn ψ hψ => H.two_times W hW hn ψ hψ) hb

end NYMomentum.Provider

end
