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
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.SectorProj
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.SectorClosed

/-!
# `DensityMatrix.prob`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- The probability `Tr(Γ 1_{𝒩 ∈ S})` that the particle number is in `S`. -/
def DensityMatrix.prob (Γ : DensityMatrix d L) (S : Set ℕ) : ℝ :=
  (ContinuousLinearMap.trace (Γ.op ∘L sectorProj d L S)).re

end NYMomentum

end
