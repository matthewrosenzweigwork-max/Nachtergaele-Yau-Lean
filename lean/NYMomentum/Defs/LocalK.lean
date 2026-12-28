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
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.LocalGraph
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.SectorOps
public import NYMomentum.Defs.Torus

/-!
# `localK`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The generator `K_n` of (3.1), the operator of `localForm`, on each `n`-particle space. -/
def localK {βs : ℝ} (W : Interaction d R) (m : Multipliers d L βs) : SectorOps d L :=
  fun n => (localGraph W m n).toLinearPMap

end NYMomentum

end
