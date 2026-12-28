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
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.C.FormBounds

/-!
# Proof of `localForm_lower_nonneg`

The proof of `localForm_lower_nonneg`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.localForm_lower_nonneg`: Section 3.1 (l. 892). -/
theorem localForm_lower_nonneg {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R)
    (h0 : ∀ x, 0 ≤ W.toFun x) (m : Multipliers d L βs) :
    ∃ C : ℝ, ∀ (n : ℕ) (ψ : sector d L n) (Dψ), IsMomentum (ψ : L2 d L n) Dψ →
      βs / 2 * (∑ j, ∑ i, ‖Dψ j i‖ ^ 2 / 2) - C * n * ‖ψ‖ ^ 2 ≤
        (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) Dψ Dψ).re :=
  by
  obtain ⟨C₀, hC⟩ := m.bdd
  refine ⟨d * (C₀ ^ 2 / βs) + |C₀|, fun n ψ Dψ _ => ?_⟩
  have h := C.lower_bound hβ W m hC (ψ : L2 d L n) Dψ
  have hv := C.symV_nonneg hβ W h0 m (ψ : L2 d L n)
  simp only [← Finset.sum_div, Submodule.norm_coe] at h hv ⊢
  linarith

end NYMomentum.Provider

end
