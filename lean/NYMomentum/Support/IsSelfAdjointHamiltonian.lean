module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.Hamiltonian
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Lib.A.FockOperator
public import NYMomentum.Support.IsSelfAdjointHamiltonianN

/-!
# `isSelfAdjoint_hamiltonian`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- Used in `propagator` (l. 205-213): `H` is self-adjoint. -/
theorem isSelfAdjoint_hamiltonian (W : Interaction d R) :
    IsSelfAdjoint (hamiltonian W L) := by exact A.isSelfAdjoint_fock _ (isSelfAdjoint_hamiltonianN W)

end NYMomentum

end
