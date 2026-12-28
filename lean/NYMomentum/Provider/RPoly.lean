module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Defs.HomK
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsCanonical
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.Space
public import NYMomentum.Support.IsSelfAdjointHomK
public import NYMomentum.Lib.M.SmoothPot

/-!
# Proof of `r_poly`

The proof of `r_poly`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Proof of `NYMomentum.r_poly`: Remark 7.3 (l. 2681-2700). -/
theorem r_poly (hd : 1 ≤ d) (W : Interaction d R) (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W.toFun)
    {β : ℝ} (hβ : 0 < β) (n : ℕ) (Γ : DensityMatrix d L)
    (hΓ : IsCanonical (homK W L β 0 0) (isSelfAdjoint_homK W L hβ 0 0) n Γ) {r : ℝ} (hr : 0 < r) :
    ∑' k : Mode d, ENNReal.ofReal (‖momentum L k‖ ^ r * Γ.N k) < ∞ :=
  M.r_poly W hW hβ n Γ hΓ hr

end NYMomentum.Provider

end
