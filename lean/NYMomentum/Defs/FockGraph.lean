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
# `fockGraph`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- The graph of the direct sum of operators `A_n` on the `n`-particle spaces. -/
def fockGraph (A : ∀ n, sector d L n →ₗ.[ℂ] sector d L n) : Submodule ℂ (Fock d L × Fock d L) where
  carrier := {u | ∀ n, (u.1 n, u.2 n) ∈ (A n).graph}
  add_mem' ha hb n := (A n).graph.add_mem (ha n) (hb n)
  zero_mem' n := (A n).graph.zero_mem
  smul_mem' c _ hu n := (A n).graph.smul_mem c (hu n)

end NYMomentum

end
