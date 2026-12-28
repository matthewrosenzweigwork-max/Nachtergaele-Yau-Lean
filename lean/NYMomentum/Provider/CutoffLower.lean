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
public import NYMomentum.Defs.Space
public import NYMomentum.Lib.J.Cutoff

/-!
# Proof of `cutoff_lower`

The proof of `cutoff_lower`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.cutoff_lower`: Section 7.3 (l. 2775-2781). -/
theorem cutoff_lower (ν : Measure (Space d)) (φ : Space d → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ p, 2 * M ≤ ‖p‖ → ‖φ p‖ ≤ Real.exp (-M ^ 2)) (j : ℕ) :
    ENNReal.ofReal ((1 - Real.exp (-M ^ 2)) * (2 * M) ^ j) * ν {p | 2 * M < ‖p‖} ≤
      ∫⁻ p, ENNReal.ofReal (‖1 - φ p‖ * ‖p‖ ^ j) ∂ν ∧
    ENNReal.ofReal ((1 - Real.exp (-2 * M ^ 2)) * (2 * M) ^ j) * ν {p | 2 * M < ‖p‖} ≤
      ∫⁻ p, ENNReal.ofReal (|1 - ‖φ p‖ ^ 2| * ‖p‖ ^ j) ∂ν :=
  ⟨NYMomentum.J.cutoff_lower_one ν φ hM hφ j, NYMomentum.J.cutoff_lower_two ν φ hM hφ j⟩

end NYMomentum.Provider

end
