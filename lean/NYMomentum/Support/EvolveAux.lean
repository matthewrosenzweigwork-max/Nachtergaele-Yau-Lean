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
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Lib.A.Evolution

/-!
# `evolve_aux`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- Used in `DensityMatrix.evolve`: `e^{-itH} Γ e^{itH}` is a state. -/
theorem evolve_aux (W : Interaction d R) (Γ : DensityMatrix d L) (t : ℝ) :
    ((propagator W t) ∘L Γ.op ∘L (propagator W (-t))).IsPositive ∧
    ((propagator W t) ∘L Γ.op ∘L (propagator W (-t))).positiveTrace = 1 := by exact A.evolve_isPositive_positiveTrace W Γ t

end NYMomentum

end
