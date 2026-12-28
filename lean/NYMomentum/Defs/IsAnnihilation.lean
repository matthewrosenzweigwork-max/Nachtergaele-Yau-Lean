module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus

/-!
# `IsAnnihilation`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- `A = a(f)`: `(a(f)Ψ)ₙ(X) = √(n+1) ∫ conj f(x) Ψₙ₊₁(x, X) dx` for every `n`. -/
def IsAnnihilation (f : Lp ℂ 2 (volume : Measure (Torus d L))) (A : Fock d L →L[ℂ] Fock d L) : Prop :=
  ∀ (Ψ : Fock d L) (n : ℕ), ∀ᵐ X : Config d L n,
    ((A Ψ n : L2 d L n) : Config d L n → ℂ) X =
      (Real.sqrt (n + 1) : ℂ) * ∫ x, conj (f x) * ((Ψ (n + 1) : L2 d L (n + 1)) : _ → ℂ) (Fin.cons x X)

end NYMomentum

end
