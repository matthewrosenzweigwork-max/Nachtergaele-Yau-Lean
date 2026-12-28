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
public import NYMomentum.Lib.H.TimeTwo
public import NYMomentum.Lib.H.TwoPoint

/-!
# Proof of `time_ii`

The proof of `time_ii`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- Proof of `NYMomentum.time_ii`: Theorem 1.3(ii) (l. 350-359). -/
theorem time_ii (W : Interaction d R) (hW : Standing W L) (Γ : DensityMatrix d L)
    (h2 : 0 < Γ.prob {n | 2 ≤ n}) :
    (∃ E : Set ℝ, dimH E = 0 ∧ ∀ t ∉ E, ∀ b > 0,
      Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop (𝓝 ∞)) ∧
    (∀ A : Set ℝ, MeasurableSet A → 0 < volume A → ∀ b > 0,
      Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * ∫⁻ t in A, (Γ.evolve W t).tail M)
        atTop (𝓝 ∞)) :=
  H.time_ii_of_two W Γ h2 fun _ hn ψ hψ => H.two_times W hW hn ψ hψ

end NYMomentum.Provider

end
