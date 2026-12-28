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
# `IteratedBlowUp`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- The divergence (6.41) for both weights `w(r) = e^{cr}` and `w(r) = e^{cr²}`, every `c > 0`:
first `liminf` in the volume, then `K → ∞`. -/
def IteratedBlowUp (μ : ℕ → Measure (Space d)) : Prop :=
  ∀ c > 0, ∀ w ∈ ({fun r => Real.exp (c * r), fun r => Real.exp (c * r ^ 2)} : Set (ℝ → ℝ)),
    Tendsto (fun K : ℝ => liminf (fun j => ∫⁻ p in {p | ‖p‖ ≤ K}, ENNReal.ofReal (w ‖p‖) ∂μ j) atTop)
      atTop (𝓝 ∞)

end NYMomentum

end
