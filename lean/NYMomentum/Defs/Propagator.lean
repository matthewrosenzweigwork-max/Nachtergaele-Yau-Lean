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
public import NYMomentum.Support.IsSelfAdjointHamiltonian
public import NYMomentum.Support.SectorClosed

/-!
# `propagator`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- The unitary group `e^{-itH}`, by the spectral theorem. -/
def propagator (W : Interaction d R) (t : ℝ) : Fock d L →L[ℂ] Fock d L :=
  ((hamiltonian W L).spectralPVM (isSelfAdjoint_hamiltonian W)).integral
    (TauCeti.BoundedBorelFunction.expSymbol (-t))

end NYMomentum

end
