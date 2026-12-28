module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Space

/-!
# `CutBlowUp`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- The divergence (5.4): for every `a > 0` and every sequence `M_j → ∞`, `∫_{|p| ≤ M_j} e^{a|p|}
dμ_j → ∞`. -/
def CutBlowUp (μ : ℕ → Measure (Space d)) : Prop :=
  ∀ a > 0, ∀ M : ℕ → ℝ, Tendsto M atTop atTop →
    Tendsto (fun j => ∫⁻ p in {p | ‖p‖ ≤ M j}, ENNReal.ofReal (Real.exp (a * ‖p‖)) ∂μ j) atTop (𝓝 ∞)

end NYMomentum

end
