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
public import NYMomentum.Lib.C.FormBounds

/-!
# Proof of `localForm_lower`

The proof of `localForm_lower`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Proof of `NYMomentum.localForm_lower`: Section 3.1 (l. 884-888). -/
theorem localForm_lower {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ C : ℝ, ∀ (ψ : sector d L n) (Dψ), IsMomentum (ψ : L2 d L n) Dψ →
      βs / 2 * (∑ j, ∑ i, ‖Dψ j i‖ ^ 2 / 2) - C * ‖ψ‖ ^ 2 ≤
        (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) Dψ Dψ).re :=
  by
  obtain ⟨C₀, hC⟩ := m.bdd
  obtain ⟨CV, -, hV⟩ := C.exists_symV_bound W m n
  refine ⟨(d * (C₀ ^ 2 / βs) + |C₀|) * n + CV, fun ψ Dψ _ => ?_⟩
  have h := C.lower_bound hβ W m hC (ψ : L2 d L n) Dψ
  have hv := (abs_le.1 (hV ψ)).1
  simp only [← Finset.sum_div, Submodule.norm_coe] at h hv ⊢
  linarith

end NYMomentum.Provider

end
