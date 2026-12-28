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
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsMomentum
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.LocalForm
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Provider.LocalFormEquiv

/-!
# `localForm_equiv`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 884-886.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 3.1 (l. 884-886). After a constant shift, the form norm is equivalent to the `H¹` norm.
-/
theorem localForm_equiv {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ c > 0, ∃ s C : ℝ, ∀ (ψ : sector d L n) (Dψ), IsMomentum (ψ : L2 d L n) Dψ →
      c * (‖ψ‖ ^ 2 + ∑ j, ∑ i, ‖Dψ j i‖ ^ 2) ≤
        (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) Dψ Dψ).re + s * ‖ψ‖ ^ 2 ∧
      (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) Dψ Dψ).re + s * ‖ψ‖ ^ 2 ≤
        C * (‖ψ‖ ^ 2 + ∑ j, ∑ i, ‖Dψ j i‖ ^ 2) :=
  by exact NYMomentum.Provider.localForm_equiv hβ W m n

end NYMomentum

end
