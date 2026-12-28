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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixM
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsCanonical
public import NYMomentum.Defs.IsGrandCanonical
public import NYMomentum.Defs.LocalK
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Standing
public import NYMomentum.Support.IsSelfAdjointLocalK
public import NYMomentum.Provider.MainIi

/-!
# `main_ii`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 278-281.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Theorem 1.1(ii) (l. 278-281). Every grand-canonical local Gibbs state, and every canonical one
with at least two particles, has `M_a(Γ) = ∞` for every `a > 0`. -/
theorem main_ii {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (hW : Standing W L)
    (m : Multipliers d L βs) (Γ : DensityMatrix d L)
    (h : IsGrandCanonical (localK W m) (isSelfAdjoint_localK hβ W m) Γ ∨
      ∃ N ≥ 2, IsCanonical (localK W m) (isSelfAdjoint_localK hβ W m) N Γ)
    {a : ℝ} (ha : 0 < a) : Γ.M a = ∞ :=
  by exact NYMomentum.Provider.main_ii hβ W hW m Γ h ha

end NYMomentum

end
