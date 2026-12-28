module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.HomK
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsNegExp
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.IsSelfAdjointHomK
public import NYMomentum.Support.SectorClosed

/-!
# `IsPartition`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- `Z = Tr exp(λ⁰𝒩 + λ⃗·P_tot - λ⁴H)` with `λ⁴ > 0`, finite and positive (l. 2440). -/
def IsPartition (W : Interaction 3 R) (L : ℝ) [Fact (0 < L)] (l0 : ℝ) (l : Space 3) {l4 : ℝ}
    (h4 : 0 < l4) (Z : ℝ) : Prop :=
  ∃ B : ∀ n, sector 3 L n →L[ℂ] sector 3 L n,
    (∀ n, IsNegExp _ (isSelfAdjoint_homK W L h4 (l0 / l4) (l4⁻¹ • l) n) (B n)) ∧
    ∑' n, (B n).positiveTrace = ENNReal.ofReal Z ∧ 0 < Z

end NYMomentum

end
