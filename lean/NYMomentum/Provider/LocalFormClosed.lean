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
public import NYMomentum.Lib.C.FormClosed

/-!
# Proof of `localForm_closed`

The proof of `localForm_closed`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.localForm_closed`: Section 3.1 (l. 886). -/
theorem localForm_closed {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ)
    (ψ : ℕ → sector d L n) (Dψ : ℕ → Fin n → Fin d → L2 d L n)
    (h : ∀ k, IsMomentum (ψ k : L2 d L n) (Dψ k)) (φ : sector d L n) (hφ : Tendsto ψ atTop (𝓝 φ))
    (hC : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      (localForm W m ((ψ k - ψ l : sector d L n) : L2 d L n) ((ψ k - ψ l : sector d L n) : L2 d L n)
        (Dψ k - Dψ l) (Dψ k - Dψ l)).re < ε) :
    ∃ Dφ, IsMomentum (φ : L2 d L n) Dφ ∧
      Tendsto (fun k => (localForm W m ((ψ k - φ : sector d L n) : L2 d L n)
        ((ψ k - φ : sector d L n) : L2 d L n) (Dψ k - Dφ) (Dψ k - Dφ)).re) atTop (𝓝 0) :=
  by
  refine (C.form_closed hβ W m (fun k => (ψ k : L2 d L n)) Dψ h (φ : L2 d L n)
    ((continuous_subtypeVal.tendsto φ).comp hφ) fun ε hε => ?_)
  exact hC ε hε

end NYMomentum.Provider

end
