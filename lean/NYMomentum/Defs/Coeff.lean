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
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.PlaneWave
public import NYMomentum.Defs.Torus

/-!
# `coeff`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The Fourier coefficient `ψ̂(P)`, the scalar product of `planeWave` with `ψ`. -/
def coeff (ψ : L2 d L n) (K : Fin n → Mode d) : ℂ := ∫ X, conj (planeWave L K X) * ψ X

end NYMomentum

end
