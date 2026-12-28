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

/-!
# Proof of `compare_weights`

The proof of `compare_weights`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.compare_weights`: (1.9) (l. 244-248). -/
theorem compare_weights {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (p : Space d) :
    Real.exp (a * ‖p‖) ≤ Real.exp (a ^ 2 / (4 * c)) * Real.exp (c * ‖p‖ ^ 2) := by
  have _ := ha
  rw [← Real.exp_add, Real.exp_le_exp]
  have h : a ^ 2 / (4 * c) + c * ‖p‖ ^ 2 - a * ‖p‖ = (a - 2 * c * ‖p‖) ^ 2 / (4 * c) := by
    field_simp
    ring
  have h2 : 0 ≤ (a - 2 * c * ‖p‖) ^ 2 / (4 * c) := by positivity
  linarith

end NYMomentum.Provider

end
