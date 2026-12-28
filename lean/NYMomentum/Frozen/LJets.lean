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
public import NYMomentum.Defs.IsAnalytic
public import NYMomentum.Defs.Jet
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Provider.LJets

/-!
# `l_jets`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 909-914.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Lemma 3.1 (l. 909-914). For an orthonormal basis of real analytic functions, some `m = n + nd +
1` of the rows (3.8) have a determinant that is not identically zero. -/
theorem l_jets (hd : 1 ≤ d) (hn : 1 ≤ n) (φ : HilbertBasis ℕ ℂ (sector d L n))
    (f : ℕ → Config d L n → ℂ) (hf : ∀ k, IsAnalytic (f k))
    (hφ : ∀ k, ((φ k : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] f k) :
    ∃ k : Fin n ⊕ (Fin n × Fin d) ⊕ Unit → ℕ, ∃ x,
      (Matrix.of fun r c => jet (f (k r)) x c).det ≠ 0 :=
  by exact NYMomentum.Provider.l_jets hd hn φ f hf hφ

end NYMomentum

end
