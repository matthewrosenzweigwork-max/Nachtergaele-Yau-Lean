module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.Space

/-!
# `DensityMatrix.M`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- The exponential moment `M_a(Γ) = L^{-d} ∑_p e^{a|p|} N_p(Γ)` of (1.7), in `[0, ∞]`. -/
def DensityMatrix.M (Γ : DensityMatrix d L) (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((L ^ d)⁻¹) *
    ∑' k : Mode d, ENNReal.ofReal (Real.exp (a * ‖momentum L k‖) * Γ.N k)

end NYMomentum

end
