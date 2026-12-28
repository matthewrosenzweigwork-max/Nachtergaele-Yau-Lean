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
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.SectorSet
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.SectorSetComplete

/-!
# `sectorProj`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- The projection `1_{𝒩 ∈ S}` onto particle numbers in `S`. -/
def sectorProj (d : ℕ) (L : ℝ) [Fact (0 < L)] (S : Set ℕ) : Fock d L →L[ℂ] Fock d L :=
  (sectorSet d L S).starProjection

end NYMomentum

end
