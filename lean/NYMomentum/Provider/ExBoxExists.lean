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
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.InteractionPeriodic
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.J.Box

/-!
# Proof of `ex_box_exists`

The proof of `ex_box_exists`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Proof of `NYMomentum.ex_box_exists`: Example 7.5, the potential (l. 2734-2740). -/
theorem ex_box_exists {δ : ℝ} (hδ : 0 < δ) (hδL : δ < L / 2) (φ : ℝ → ℝ)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (h0 : ∀ x, 0 ≤ φ x) (hev : ∀ x, φ (-x) = φ x)
    (hint : ∫ x, φ x = 1) (hsupp : tsupport φ ⊆ Set.Icc (-δ) δ) :
    ∃ W : Interaction 1 (L / 2 + δ),
      (∀ x : Space 1, W.toFun x = ∫ y in Set.Icc (-(L / 2)) (L / 2), φ (x 0 - y)) ∧
      W.toFun ≠ 0 ∧ ∀ x, W.periodic L x = 1 :=
  have _ := h0
  NYMomentum.J.ex_box_exists hδ hδL hs.continuous hev hint hsupp

end NYMomentum.Provider

end
