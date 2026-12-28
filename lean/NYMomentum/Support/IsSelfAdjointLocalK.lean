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
public import NYMomentum.Defs.LocalK
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.C.FormOperator
public import NYMomentum.Support.SectorClosed

/-!
# `isSelfAdjoint_localK`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Used in `IsLocalGibbs` (l. 886-892): `K_n` is self-adjoint if `β ≥ β_* > 0`. -/
theorem isSelfAdjoint_localK {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) (n : ℕ) : IsSelfAdjoint (localK W m n) := by
  rw [C.localK_eq_formOp]; exact C.isSelfAdjoint_formOp hβ W m n

end NYMomentum

end
