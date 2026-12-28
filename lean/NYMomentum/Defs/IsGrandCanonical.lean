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
# `IsGrandCanonical`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- `Γ = ⨁ e^{-A_n} / ∑_n Tr e^{-A_n}`, a grand-canonical state; the partition function is finite.
-/
def IsGrandCanonical (A : SectorOps d L) (hA : ∀ n, IsSelfAdjoint (A n)) (Γ : DensityMatrix d L) :
    Prop :=
  ∃ B : ∀ n, sector d L n →L[ℂ] sector d L n, (∀ n, IsNegExp (A n) (hA n) (B n)) ∧
    ∑' n, (B n).positiveTrace ≠ ∞ ∧
    ∀ (Ψ : Fock d L) (n : ℕ),
      Γ.op Ψ n = (((∑' n, (B n).positiveTrace).toReal⁻¹ : ℝ) : ℂ) • B n (Ψ n)

end NYMomentum

end
