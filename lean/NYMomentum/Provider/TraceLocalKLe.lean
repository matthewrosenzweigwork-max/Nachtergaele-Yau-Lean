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
public import NYMomentum.Defs.FreeInteraction
public import NYMomentum.Defs.HomK
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsNegExp
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.LocalK
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.C.FreeHeat
public import NYMomentum.Support.IsSelfAdjointHomK
public import NYMomentum.Support.IsSelfAdjointLocalK
public import NYMomentum.Support.SectorClosed

/-!
# Proof of `trace_localK_le`

The proof of `trace_localK_le`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.trace_localK_le`: Section 3.1 (l. 889-891). -/
theorem trace_localK_le {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ C : ℝ, ∀ B B₀ : sector d L n →L[ℂ] sector d L n,
      IsNegExp _ (isSelfAdjoint_localK hβ W m n) B →
      IsNegExp (homK (freeInteraction d) L (βs / 2) 0 0 n)
        (isSelfAdjoint_homK (freeInteraction d) L (half_pos hβ) 0 0 n) B₀ →
      B.positiveTrace ≤ ENNReal.ofReal (Real.exp C) * B₀.positiveTrace ∧ B₀.positiveTrace < ∞ :=
  by
  obtain ⟨C₀, -, κ, b, hB⟩ := C.exists_trace_bound hβ W m n (isSelfAdjoint_localK hβ W m n)
  refine ⟨C₀, fun B B₀ h h₀ => ?_⟩
  rw [C.positiveTrace_free hβ _ h₀ b]
  exact ⟨hB B h, C.gaussWeight_lt_top b (by positivity)⟩

end NYMomentum.Provider

end
