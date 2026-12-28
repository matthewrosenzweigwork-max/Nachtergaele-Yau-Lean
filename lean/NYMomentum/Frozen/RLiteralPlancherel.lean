module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Laplacian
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
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Defs.IsOneParticle
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Provider.RLiteralPlancherel

/-!
# `r_literal_plancherel`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 389-415.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Remark 1.5, first display (l. 389-400). `(2π)^{-d} ∫ ⟨u_p, γu_p⟩ dp = Tr γ = Tr(Γ𝒩)`, as an
identity in `[0, ∞]`. -/
theorem r_literal_plancherel (Γ : DensityMatrix d L)
    (γ : Lp ℂ 2 (volume : Measure (Torus d L)) →L[ℂ] Lp ℂ 2 (volume : Measure (Torus d L)))
    (hγ : IsOneParticle Γ γ) (u : Space d → Lp ℂ 2 (volume : Measure (Torus d L)))
    (hu : ∀ p, (u p : Torus d L → ℂ) =ᵐ[volume] boxWave L p) :
    ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) * ∫⁻ p, ENNReal.ofReal (⟪u p, γ (u p)⟫_ℂ).re =
        γ.positiveTrace ∧
      γ.positiveTrace = ∑' k : Mode d, ENNReal.ofReal (Γ.N k) :=
  by exact NYMomentum.Provider.r_literal_plancherel Γ γ hγ u hu

end NYMomentum

end
