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
public import NYMomentum.Support.IsSelfAdjointHomK
public import NYMomentum.Support.IsSelfAdjointLocalK
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Provider.TraceLocalKLe

/-!
# `trace_localK_le`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 889-891.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 3.1 (l. 889-891). `Tr_n e^{-K_n} ≤ e^{C_n} Tr_n e^{-β_*T_n/2} < ∞`. -/
theorem trace_localK_le {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ C : ℝ, ∀ B B₀ : sector d L n →L[ℂ] sector d L n,
      IsNegExp _ (isSelfAdjoint_localK hβ W m n) B →
      IsNegExp (homK (freeInteraction d) L (βs / 2) 0 0 n)
        (isSelfAdjoint_homK (freeInteraction d) L (half_pos hβ) 0 0 n) B₀ →
      B.positiveTrace ≤ ENNReal.ofReal (Real.exp C) * B₀.positiveTrace ∧ B₀.positiveTrace < ∞ :=
  by exact NYMomentum.Provider.trace_localK_le hβ W m n

end NYMomentum

end
