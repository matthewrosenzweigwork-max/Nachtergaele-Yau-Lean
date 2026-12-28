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
public import NYMomentum.Defs.Tube

/-!
# `ExpGrowth`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Holomorphy on the tube and `|B| ≤ C_K e^{C_K M}` on compact sets `K`, with `C_K = G K`. -/
structure ExpGrowth {D : ℕ} (τ : ℝ) (G : Set (EuclideanSpace ℂ (Fin D)) → ℝ) (M : ℝ)
    (B : EuclideanSpace ℂ (Fin D) → ℂ) : Prop where
  holo : DifferentiableOn ℂ B (tube D τ)
  growth : ∀ K ⊆ tube D τ, IsCompact K → ∀ z ∈ K, ‖B z‖ ≤ G K * Real.exp (G K * M)

end NYMomentum

end
