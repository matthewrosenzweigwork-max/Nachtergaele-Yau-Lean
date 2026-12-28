module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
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
public import NYMomentum.Defs.Standing
public import NYMomentum.Provider.MainIStationary

/-!
# `main_i_stationary`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 276-277.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- Theorem 1.1(i), stationary states (l. 276-277). A stationary state with the same property has
`M_a(Γ) = ∞` for every `a > 0`. -/
theorem main_i_stationary (W : Interaction d R) (hW : Standing W L) (Γ : DensityMatrix d L)
    (hs : ∀ t, Γ.evolve W t = Γ) (h2 : 0 < Γ.prob {n | 2 ≤ n}) {a : ℝ} (ha : 0 < a) :
    Γ.M a = ∞ :=
  by exact NYMomentum.Provider.main_i_stationary W hW Γ hs h2 ha

end NYMomentum

end
