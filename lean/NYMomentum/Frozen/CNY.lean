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
public import NYMomentum.Defs.AssumptionI
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixGaussian
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsGrandCanonical
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.SectorOps
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Provider.CNY

/-!
# `c_NY`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 284-292.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Corollary 1.2 (l. 284-292). For Assumption I, `L > 2R` and any grand-canonical state with a
self-adjoint, number-preserving exponent, the high-momentum bound (1.8) fails on `[0, T₀L]`, even
with constants depending on `L`. -/
theorem c_NY (W : Interaction 3 R) (hI : AssumptionI W) (hL : 2 * R < L)
    (A : SectorOps 3 L) (hA : ∀ n, IsSelfAdjoint (A n)) (Γ : DensityMatrix 3 L)
    (hΓ : IsGrandCanonical A hA Γ) {T₀ : ℝ} (hT : 0 < T₀) :
    ¬ ∃ c > 0, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 (T₀ * L), (Γ.evolve W t).gaussian c ≤ ENNReal.ofReal C :=
  by exact NYMomentum.Provider.c_NY W hI hL A hA Γ hΓ hT

end NYMomentum

end
