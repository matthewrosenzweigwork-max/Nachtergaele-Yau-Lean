module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.HamiltonianN
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Lib.A.EnergyOperator

/-!
# `isSelfAdjoint_hamiltonianN`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- Used in `sectorPropagator` (l. 211-213): `H_n` is self-adjoint. -/
theorem isSelfAdjoint_hamiltonianN (W : Interaction d R) (n : ℕ) :
    IsSelfAdjoint (hamiltonianN W L n) := by
  refine A.isSelfAdjoint_energyGraph W (fun σ K => ?_) 1
  exact Equiv.sum_comp σ fun j => ‖momentum L (K j)‖ ^ 2 / 2

end NYMomentum

end
