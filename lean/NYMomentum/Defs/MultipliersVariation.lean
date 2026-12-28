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

/-!
# `Multipliers.variation`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- The variation (6.16) of `√β` over the range of the interaction, an essential supremum; `‖rep (x
- y)‖` is the distance on the torus. -/
def Multipliers.variation {βs L : ℝ} [Fact (0 < L)] (m : Multipliers d L βs) (R : ℝ) : ℝ≥0∞ :=
  essSup (fun z : Torus d L × Torus d L =>
    if ‖rep (z.1 - z.2)‖ ≤ R then ENNReal.ofReal |√(m.β z.1) - √(m.β z.2)| else 0) volume

end NYMomentum

end
