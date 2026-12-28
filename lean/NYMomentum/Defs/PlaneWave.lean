module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Mode

/-!
# `planeWave`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The normalized plane wave `L^{-nd/2} ∏ⱼ exp(i pⱼ·xⱼ)` of `n` particles, `pⱼ = 2πKⱼ/L`. -/
def planeWave (L : ℝ) (K : Fin n → Mode d) (X : Config d L n) : ℂ :=
  ((L ^ (-(n * d : ℝ) / 2) : ℝ) : ℂ) * ∏ j, ∏ i, AddCircle.fourier (K j i) (X j i)

end NYMomentum

end
