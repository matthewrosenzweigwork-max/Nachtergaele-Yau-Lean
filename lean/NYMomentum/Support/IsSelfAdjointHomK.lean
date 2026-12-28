module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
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
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Lib.A.EnergyOperator

/-!
# `isSelfAdjoint_homK`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- Used in the homogeneous Gibbs states (l. 1950): `β(H_n - α·P_tot - μn)` is self-adjoint. -/
theorem isSelfAdjoint_homK (W : Interaction d R) (L : ℝ) [Fact (0 < L)] {β : ℝ} (hβ : 0 < β)
    (μ : ℝ) (α : Space d) (n : ℕ) : IsSelfAdjoint (homK W L β μ α n) := by
  refine A.isSelfAdjoint_energyGraph W (fun σ K => ?_) β
  exact congrArg (fun r : ℝ => β * (r - μ * n))
    (Equiv.sum_comp σ fun j => ‖momentum L (K j)‖ ^ 2 / 2 - ⟪α, momentum L (K j)⟫_ℝ)

end NYMomentum

end
