module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Propagator
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.EvolveAux
public import NYMomentum.Support.SectorClosed

/-!
# `DensityMatrix.evolve`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- The evolved state `Γ(t) = e^{-itH} Γ e^{itH}` (l. 213-214). -/
def DensityMatrix.evolve (Γ : DensityMatrix d L) (W : Interaction d R) (t : ℝ) :
    DensityMatrix d L :=
  ⟨(propagator W t) ∘L Γ.op ∘L (propagator W (-t)), (evolve_aux W Γ t).1, (evolve_aux W Γ t).2⟩

end NYMomentum

end
