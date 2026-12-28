module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Coeff
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.PairPotential
public import NYMomentum.Defs.PlaneWave
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.A.MulPotential

/-!
# `energyGraph`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}
variable {R : ℝ}

/-- The graph of `m(P) + s·V_n` on antisymmetric functions, `m(P)` acting on Fourier coefficients.
The domain consists of all `ψ` for which the result is in `L²`. -/
def energyGraph (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (n : ℕ)
    (m : (Fin n → Mode d) → ℝ) (s : ℝ) : Submodule ℂ (sector d L n × sector d L n) where
  carrier := {u | ∀ K, coeff (u.2 : L2 d L n) K = (m K : ℂ) * coeff (u.1 : L2 d L n) K
      + ∫ X, conj (planeWave L K X) * ((s * pairPotential W X : ℝ) : ℂ) * (u.1 : L2 d L n) X}
  add_mem' := by exact fun ha hb => A.EnergyRel.add ha hb
  zero_mem' := by exact A.EnergyRel.zero W m s
  smul_mem' := by exact fun c _ h => A.EnergyRel.smul c h

end NYMomentum

end
