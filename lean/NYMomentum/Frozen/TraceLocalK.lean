module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsNegExp
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.LocalK
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.IsSelfAdjointLocalK
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Provider.TraceLocalK

/-!
# `trace_localK`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 889-893.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 3.1 (l. 889-893). `0 < Tr_n e^{-K_n} < ∞`. -/
theorem trace_localK {βs : ℝ} (hd : 1 ≤ d) (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) (n : ℕ) :
    ∃ B : sector d L n →L[ℂ] sector d L n, IsNegExp _ (isSelfAdjoint_localK hβ W m n) B ∧
      0 < B.positiveTrace ∧ B.positiveTrace < ∞ :=
  by exact NYMomentum.Provider.trace_localK hd hβ W m n

end NYMomentum

end
