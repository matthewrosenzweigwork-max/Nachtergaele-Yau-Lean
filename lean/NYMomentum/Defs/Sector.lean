module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.PermMeasure

/-!
# `sector`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The `n`-particle space `⋀ⁿ L²(Λ)`: `ψ(x_{σ1}, …, x_{σn}) = sgn σ · ψ(x)` for every permutation
`σ`. -/
def sector (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) : Submodule ℂ (L2 d L n) :=
  ⨅ σ : Equiv.Perm (Fin n), LinearMap.ker
    ((Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_perm (d := d) (L := L) σ)).toContinuousLinearMap
      - ((Equiv.Perm.sign σ : ℤ) : ℂ) • ContinuousLinearMap.id ℂ (L2 d L n)).toLinearMap

end NYMomentum

end
