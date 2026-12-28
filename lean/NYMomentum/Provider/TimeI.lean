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
public import NYMomentum.Lib.H.TimeOne
public import NYMomentum.Lib.H.TwoPoint

/-!
# Proof of `time_i`

The proof of `time_i`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- Proof of `NYMomentum.time_i`: Theorem 1.3(i) (l. 343-349). -/
theorem time_i (W : Interaction d R) (hW : Standing W L) (Γ : DensityMatrix d L)
    (h2 : 0 < Γ.prob {n | 2 ≤ n}) :
    (∀ a K : ℝ, 0 < a → 0 < K → ∀ s t : ℝ,
      ({τ | (Γ.evolve W τ).M a ≤ ENNReal.ofReal K} ∩ Set.Icc s t).Finite) ∧
    {τ | ∃ a > 0, (Γ.evolve W τ).M a < ∞}.Countable :=
  H.time_i_of_two W Γ h2 fun _ hn ψ hψ => H.two_times W hW hn ψ hψ

end NYMomentum.Provider

end
