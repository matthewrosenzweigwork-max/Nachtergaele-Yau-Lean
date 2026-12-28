module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.PermMeasure

/-!
# `isClosed_sector`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Used in `Fock`-space constructions: the `n`-particle space is closed, hence complete. -/
theorem isClosed_sector : IsClosed (sector d L n : Set (L2 d L n)) := by
  rw [sector, Submodule.coe_iInf]
  exact isClosed_iInter fun σ => ContinuousLinearMap.isClosed_ker _

instance : CompleteSpace (sector d L n) := isClosed_sector.completeSpace_coe

end NYMomentum

end
