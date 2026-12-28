module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Torus

/-!
# `planeWave1`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- The normalized plane wave `e_p(x) = L^{-d/2} e^{ip·x}` of one particle. -/
def planeWave1 (L : ℝ) [Fact (0 < L)] (k : Mode d) (x : Torus d L) : ℂ :=
  ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ∏ i, AddCircle.fourier (k i) (x i)

end NYMomentum

end
