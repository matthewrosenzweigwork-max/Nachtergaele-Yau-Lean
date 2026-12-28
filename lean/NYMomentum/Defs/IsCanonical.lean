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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.IsNegExp
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.SectorOps
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.SectorClosed

/-!
# `IsCanonical`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- `Γ = e^{-A_N} / Tr e^{-A_N}`, a canonical state with `N` particles; the trace is finite. -/
def IsCanonical (A : SectorOps d L) (hA : ∀ n, IsSelfAdjoint (A n)) (N : ℕ)
    (Γ : DensityMatrix d L) : Prop :=
  ∃ B : sector d L N →L[ℂ] sector d L N, IsNegExp (A N) (hA N) B ∧ B.positiveTrace ≠ ∞ ∧
    ∀ Ψ : Fock d L, Γ.op Ψ N = ((B.positiveTrace.toReal⁻¹ : ℝ) : ℂ) • B (Ψ N) ∧
      ∀ n ≠ N, Γ.op Ψ n = 0

end NYMomentum

end
