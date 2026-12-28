module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.PlaneWave1
public import NYMomentum.Defs.Torus

/-!
# `memLp_planeWave1`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- Used in `occupation`: plane waves are square integrable. -/
theorem memLp_planeWave1 (k : Mode d) :
    MemLp (planeWave1 L k) 2 (volume : Measure (Torus d L)) := by
  have hc : Continuous (planeWave1 L k) := by
    unfold planeWave1
    fun_prop
  exact hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end NYMomentum

end
