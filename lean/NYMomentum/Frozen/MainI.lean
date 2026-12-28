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
public import NYMomentum.Provider.MainI

/-!
# `main_i`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 268-275.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- Theorem 1.1(i) (l. 268-275). If there are at least two particles with positive probability, the
exponential moment `M_a(Γ(t))` has infinite integral over every time interval of positive length. -/
theorem main_i (W : Interaction d R) (hW : Standing W L) (Γ : DensityMatrix d L)
    (h2 : 0 < Γ.prob {n | 2 ≤ n}) {a : ℝ} (ha : 0 < a) {s t : ℝ} (hst : s < t) :
    ∫⁻ τ in Set.Icc s t, (Γ.evolve W τ).M a = ∞ :=
  by exact NYMomentum.Provider.main_i W hW Γ h2 ha hst

end NYMomentum

end
