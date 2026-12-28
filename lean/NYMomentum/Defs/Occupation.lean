module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Annihilation
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.PlaneWave1
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.MemLpPlaneWave1
public import NYMomentum.Support.SectorClosed

/-!
# `occupation`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- The occupation number operator `n_p = a_p^* a_p`, with `a_p = a(e_p)`. -/
def occupation (L : ℝ) [Fact (0 < L)] (k : Mode d) : Fock d L →L[ℂ] Fock d L :=
  (annihilation (memLp_planeWave1 (L := L) k).toLp).adjoint ∘L annihilation (memLp_planeWave1 k).toLp

end NYMomentum

end
