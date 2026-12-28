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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.FockGraph
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.SectorOps
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.IsSelfAdjointFockGraph
public import NYMomentum.Support.SectorClosed

/-!
# `DensityMatrix.expect`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- `Tr(ΓA) = sup_m Tr(Γ A 1_{|A| ≤ m})` in `[0, ∞]`, for `A = ⨁ A_n ≥ 0`. It is used only for `A =
H + B𝒩 ≥ 0`. -/
def DensityMatrix.expect {L : ℝ} [Fact (0 < L)] (Γ : DensityMatrix d L) (A : SectorOps d L)
    (hA : ∀ n, IsSelfAdjoint (A n)) : ℝ≥0∞ :=
  ⨆ m : ℕ, ENNReal.ofReal (ContinuousLinearMap.trace (Γ.op ∘L
    (((fockGraph A).toLinearPMap.spectralPVM (isSelfAdjoint_fockGraph A hA)).integral
      (TauCeti.BoundedBorelFunction.truncate (fun s : ℝ => (s : ℂ)) (by fun_prop) m)))).re

end NYMomentum

end
