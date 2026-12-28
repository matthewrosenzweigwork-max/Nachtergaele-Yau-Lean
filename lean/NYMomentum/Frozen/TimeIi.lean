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
public import NYMomentum.Defs.DensityMatrixProb
public import NYMomentum.Defs.DensityMatrixTail
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Standing
public import NYMomentum.Provider.TimeIi

/-!
# `time_ii`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 350-359.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- Theorem 1.3(ii) (l. 350-359). Outside a set of times of Hausdorff dimension zero, `e^{bM} R_t(M)
→ ∞` for every `b > 0`. The same holds for the tail integrated over any set of times of positive
measure. -/
theorem time_ii (W : Interaction d R) (hW : Standing W L) (Γ : DensityMatrix d L)
    (h2 : 0 < Γ.prob {n | 2 ≤ n}) :
    (∃ E : Set ℝ, dimH E = 0 ∧ ∀ t ∉ E, ∀ b > 0,
      Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop (𝓝 ∞)) ∧
    (∀ A : Set ℝ, MeasurableSet A → 0 < volume A → ∀ b > 0,
      Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * ∫⁻ t in A, (Γ.evolve W t).tail M)
        atTop (𝓝 ∞)) :=
  by exact NYMomentum.Provider.time_ii W hW Γ h2

end NYMomentum

end
