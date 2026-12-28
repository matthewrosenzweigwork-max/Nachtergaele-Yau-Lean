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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Defs.FreeInteraction
public import NYMomentum.Defs.IsLocalGibbs
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.MultipliersScale
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.SymbolK
public import NYMomentum.Defs.Torus
public import NYMomentum.Provider.PFreeI

/-!
# `p_free_i`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2494-2508.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- Proposition 7.1(i), (7.3) (l. 2494-2508). Free gas with nonconstant multipliers: the truncated
Gaussian moment converges to the phase-space integral, at all times; the time may depend on `L`. -/
theorem p_free_i (hd : 1 ≤ d) (hL : Tendsto Ls atTop atTop) {βs : ℝ} (hβ : 0 < βs)
    (m : Multipliers d 1 βs) (Γ : ∀ j, DensityMatrix d (Ls j))
    (hΓ : ∀ j, IsLocalGibbs hβ (freeInteraction d) (m.scale (Ls j)) (Γ j)) {K c : ℝ}
    (hK : 0 < K) (hc : 0 < c) (t : ℕ → ℝ) :
    Tendsto (fun j => ∫⁻ p in {p | ‖p‖ ≤ K}, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2))
        ∂((Γ j).evolve (freeInteraction d) (t j)).momentumMeasure) atTop
      (𝓝 (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * ∫ p in {p : Space d | ‖p‖ ≤ K}, ∫ X : Torus d 1,
        Real.exp (c * ‖p‖ ^ 2) / (1 + Real.exp (symbolK m X p))))) :=
  by exact NYMomentum.Provider.p_free_i hd hL hβ m Γ hΓ hK hc t

end NYMomentum

end
