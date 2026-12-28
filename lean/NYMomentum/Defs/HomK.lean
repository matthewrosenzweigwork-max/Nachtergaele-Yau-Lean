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
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.EnergyGraph
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.SectorOps
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus

/-!
# `homK`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- `β(H - α·P_tot - μ𝒩)` on each `n`-particle space. -/
def homK (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (β μ : ℝ) (α : Space d) : SectorOps d L :=
  fun n => (energyGraph W L n
    (fun K => β * (∑ j, (‖momentum L (K j)‖ ^ 2 / 2 - ⟪α, momentum L (K j)⟫_ℝ) - μ * n)) β).toLinearPMap

end NYMomentum

end
