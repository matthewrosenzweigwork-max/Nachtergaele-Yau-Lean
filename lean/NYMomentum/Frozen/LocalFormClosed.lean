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
public import NYMomentum.Provider.LocalFormClosed

/-!
# `localForm_closed`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 886.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 3.1 (l. 886). The form of `K_n` is closed. -/
theorem localForm_closed {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ)
    (ψ : ℕ → sector d L n) (Dψ : ℕ → Fin n → Fin d → L2 d L n)
    (h : ∀ k, IsMomentum (ψ k : L2 d L n) (Dψ k)) (φ : sector d L n) (hφ : Tendsto ψ atTop (𝓝 φ))
    (hC : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      (localForm W m ((ψ k - ψ l : sector d L n) : L2 d L n) ((ψ k - ψ l : sector d L n) : L2 d L n)
        (Dψ k - Dψ l) (Dψ k - Dψ l)).re < ε) :
    ∃ Dφ, IsMomentum (φ : L2 d L n) Dφ ∧
      Tendsto (fun k => (localForm W m ((ψ k - φ : sector d L n) : L2 d L n)
        ((ψ k - φ : sector d L n) : L2 d L n) (Dψ k - Dφ) (Dψ k - Dφ)).re) atTop (𝓝 0) :=
  by exact NYMomentum.Provider.localForm_closed hβ W m n ψ Dψ h φ hφ hC

end NYMomentum

end
