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
# `DensityMatrix.tail`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- The momentum tail `R(M) = L^{-d} ∑_{|p| > M} N_p(Γ)`, in `[0, ∞]`. -/
def DensityMatrix.tail (Γ : DensityMatrix d L) (M : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((L ^ d)⁻¹) *
    ∑' k : {k : Mode d // M < ‖momentum L k‖}, ENNReal.ofReal (Γ.N k)

end NYMomentum

end
