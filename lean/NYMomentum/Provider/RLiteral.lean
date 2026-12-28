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
public import NYMomentum.Defs.BoxWave
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixProb
public import NYMomentum.Defs.IsOneParticle
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.I.Literal

/-!
# Proof of `r_literal`

The proof of `r_literal`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Proof of `NYMomentum.r_literal`: Remark 1.5 (l. 381-415). -/
theorem r_literal (hd : 1 ≤ d) (Γ : DensityMatrix d L) (h1 : 0 < Γ.prob {n | 1 ≤ n})
    (γ : Lp ℂ 2 (volume : Measure (Torus d L)) →L[ℂ] Lp ℂ 2 (volume : Measure (Torus d L)))
    (hγ : IsOneParticle Γ γ) (u : Space d → Lp ℂ 2 (volume : Measure (Torus d L)))
    (hu : ∀ p, (u p : Torus d L → ℂ) =ᵐ[volume] boxWave L p) {c : ℝ} (hc : 0 < c) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2) * (⟪u p, γ (u p)⟫_ℂ).re) = ∞ :=
  I.literal hd Γ h1 γ hγ u hu hc

end NYMomentum.Provider

end
