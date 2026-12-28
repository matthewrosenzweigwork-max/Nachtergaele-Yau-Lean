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
public import NYMomentum.Provider.LemSpread

/-!
# `lem_spread`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 1010-1022.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Lemma 4.1 (l. 1010-1022). Exponential smallness on a ball spreads to a larger ball with half the
rate. The gain `δ` depends only on the centre, the rate, the tube, the growth bounds and the range
of radii. -/
theorem lem_spread {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) {c τ r₀ r₁ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hr₀ : 0 < r₀) (G : Set (EuclideanSpace ℂ (Fin D)) → ℝ) :
    ∃ δ > 0, ∀ (ι : Type) (M : ι → ℝ) (B : ι → EuclideanSpace ℂ (Fin D) → ℂ), (∀ i, 0 ≤ M i) →
      (∀ i, ExpGrowth τ G (M i) (B i)) → ∀ r ∈ Set.Icc r₀ r₁, ∀ C : ℝ,
      (∀ i, ∀ y ∈ Metric.ball x r, ‖B i (realPt y)‖ ≤ C * Real.exp (-c * M i)) →
      ∃ C' > 0, ∀ i, ∀ y ∈ Metric.ball x (r + δ),
        ‖B i (realPt y)‖ ≤ C' * Real.exp (-(c / 2) * M i) :=
  by exact NYMomentum.Provider.lem_spread x hc hτ hr₀ G

end NYMomentum

end
