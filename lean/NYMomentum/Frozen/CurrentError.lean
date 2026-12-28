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
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.KineticCurrent
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Provider.CurrentError

/-!
# `current_error`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2797-2804.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Section 7.3 (l. 2797-2804). If the third moment is finite, the sum over all modes converges
absolutely and gives the mean error of the kinetic current; it vanishes for symmetric occupations
and a real even cutoff. -/
theorem current_error (Γ : DensityMatrix d L) (i : Fin d) (φ : Space d → ℂ)
    {M : ℝ} (hφ : ∀ p, 2 * M ≤ ‖p‖ → ‖φ p‖ ≤ Real.exp (-M ^ 2))
    (h3 : ∑' k : Mode d, ENNReal.ofReal (‖momentum L k‖ ^ 3 * Γ.N k) < ∞) :
    (Summable fun k : Mode d =>
      (1 - ‖φ (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k) ∧
    Tendsto (fun S : Finset (Mode d) => ((L ^ d)⁻¹ : ℂ) * ∫ x : Torus d L, ContinuousLinearMap.trace
        (Γ.op ∘L (kineticCurrent L S 1 i x - kineticCurrent L S (fun k => φ (momentum L k)) i x)))
      atTop (𝓝 ((1 / 2 * (L ^ d)⁻¹ * ∑' k : Mode d,
        (1 - ‖φ (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k : ℝ) : ℂ)) ∧
    ((∀ k, Γ.N (-k) = Γ.N k) → (∀ p, φ (-p) = φ p) → (∀ p, (φ p).im = 0) →
      ∑' k : Mode d,
        (1 - ‖φ (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k = 0) :=
  by exact NYMomentum.Provider.current_error Γ i φ hφ h3

end NYMomentum

end
