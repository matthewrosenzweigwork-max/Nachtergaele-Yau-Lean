module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Rep
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus

/-!
# `Interaction.periodic`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- The periodization `W_L(x) = ∑_{k ∈ ℤ^d} W(x + Lk)`; it equals `W` on the centred cube if `L >
2R`, see `periodic_eq`. -/
def Interaction.periodic (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (x : Torus d L) : ℝ :=
  ∑' k : Mode d, W.toFun (rep x + WithLp.toLp 2 fun i => L * (k i : ℝ))

end NYMomentum

end
