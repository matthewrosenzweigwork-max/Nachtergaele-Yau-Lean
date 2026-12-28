module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.ExpGrowth
public import NYMomentum.Defs.RealPt
public import NYMomentum.Lib.D.Unique

/-!
# Proof of `cor_unique_sup`

The proof of `cor_unique_sup`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.cor_unique_sup`: Corollary 4.2, `p = ∞` (l. 1055-1066). -/
theorem cor_unique_sup {D : ℕ} {τ : ℝ} (hτ : 0 < τ) (G : Set (EuclideanSpace ℂ (Fin D)) → ℝ)
    (M : ℕ → ℝ) (hM : Tendsto M atTop atTop) (B : ℕ → EuclideanSpace ℂ (Fin D) → ℂ)
    (hB : ∀ i, ExpGrowth τ G (M i) (B i)) (f : EuclideanSpace ℝ (Fin D) → ℂ) (hf : Continuous f)
    (hsup : ∀ K, IsCompact K → ∃ C c : ℝ, 0 < c ∧ ∀ i, ∀ y ∈ K,
      ‖B i (realPt y) - f y‖ ≤ C * Real.exp (-c * M i))
    (x : EuclideanSpace ℝ (Fin D)) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ y ∈ Metric.ball x r, f y = 0) : f = 0 :=
  by
  exact NYMomentum.D.unique_sup hτ G M hM B hB f hsup x hr h0

end NYMomentum.Provider

end
