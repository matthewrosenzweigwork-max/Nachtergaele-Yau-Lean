module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.EnergyGraph
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus

/-!
# `hamiltonianN`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- The Hamiltonian (1.6), `H_n = -½ ∑ⱼ Δⱼ + V_n`, on the `n`-particle space. -/
def hamiltonianN (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    sector d L n →ₗ.[ℂ] sector d L n :=
  (energyGraph W L n (fun K => ∑ j, ‖momentum L (K j)‖ ^ 2 / 2) 1).toLinearPMap

end NYMomentum

end
