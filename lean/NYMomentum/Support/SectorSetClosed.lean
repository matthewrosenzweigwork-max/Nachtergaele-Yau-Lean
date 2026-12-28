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
public import NYMomentum.Defs.Torus

/-!
# `isClosed_sectorSet`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- Used in `sectorProj`: this subspace is closed, hence complete. -/
theorem isClosed_sectorSet (S : Set ℕ) :
    IsClosed ((⨅ n ∈ Sᶜ, LinearMap.ker (lp.evalCLM ℂ (fun n : ℕ => sector d L n) 2 n).toLinearMap :
      Submodule ℂ (Fock d L)) : Set (Fock d L)) := by
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun n => isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _

end NYMomentum

end
