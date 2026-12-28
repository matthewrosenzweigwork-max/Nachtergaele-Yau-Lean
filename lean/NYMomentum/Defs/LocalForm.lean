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
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.InteractionPeriodic
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Torus

/-!
# `localForm`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The form of `K_n`: (3.5) summed over the particles, plus `∑_{i<j} ½(β(xᵢ) + β(xⱼ)) W_L(xᵢ -
xⱼ)`. -/
def localForm {βs : ℝ} (W : Interaction d R) (m : Multipliers d L βs)
    (f g : L2 d L n) (Df Dg : Fin n → Fin d → L2 d L n) : ℂ :=
  ∫ X : Config d L n,
    ((1 / 2 : ℂ) * ∑ j, ∑ i, (m.β (X j) : ℂ) * (conj (Df j i X) * Dg j i X)
      - (1 / 2 : ℂ) * ∑ j, ∑ i, ((m.ξ (X j)).ofLp i : ℂ) *
          (conj (f X) * Dg j i X + conj (Df j i X) * g X)
      - ∑ j, (m.ζ (X j) : ℂ) * (conj (f X) * g X)
      + ∑ i, ∑ j ∈ Finset.Ioi i,
          (((m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) : ℝ) : ℂ) * (conj (f X) * g X))

end NYMomentum

end
