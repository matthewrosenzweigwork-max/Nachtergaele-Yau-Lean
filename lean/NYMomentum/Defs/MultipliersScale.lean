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
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Rep
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.C.ScaleMap

/-!
# `Multipliers.scale`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- The multipliers (6.14), `(ζ, ξ, β)(x) = (ζ₀, ξ₀, β₀)(x/L)`. -/
def Multipliers.scale {βs : ℝ} (m : Multipliers d 1 βs) (L : ℝ) [Fact (0 < L)] :
    Multipliers d L βs where
  ζ x := m.ζ fun i => ((rep x).ofLp i / L : ℝ)
  ξ x := m.ξ fun i => ((rep x).ofLp i / L : ℝ)
  β x := m.β fun i => ((rep x).ofLp i / L : ℝ)
  meas := by exact ⟨m.meas.1.comp C.continuous_scaleMap.measurable,
    m.meas.2.1.comp C.continuous_scaleMap.measurable, m.meas.2.2.comp C.continuous_scaleMap.measurable⟩
  bdd := by exact m.bdd.imp fun _ h => C.quasiMeasurePreserving_scaleMap.ae h
  lower := by exact C.quasiMeasurePreserving_scaleMap.ae m.lower

end NYMomentum

end
