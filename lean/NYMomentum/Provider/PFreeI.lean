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
public import NYMomentum.Lib.I.FreeLimit

/-!
# Proof of `p_free_i`

The proof of `p_free_i`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)]

/-- Proof of `NYMomentum.p_free_i`: Proposition 7.1(i), (7.3) (l. 2494-2508). -/
theorem p_free_i (hd : 1 ≤ d) (hL : Tendsto Ls atTop atTop) {βs : ℝ} (hβ : 0 < βs)
    (m : Multipliers d 1 βs) (Γ : ∀ j, DensityMatrix d (Ls j))
    (hΓ : ∀ j, IsLocalGibbs hβ (freeInteraction d) (m.scale (Ls j)) (Γ j)) {K c : ℝ}
    (hK : 0 < K) (hc : 0 < c) (t : ℕ → ℝ) :
    Tendsto (fun j => ∫⁻ p in {p | ‖p‖ ≤ K}, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2))
        ∂((Γ j).evolve (freeInteraction d) (t j)).momentumMeasure) atTop
      (𝓝 (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * ∫ p in {p : Space d | ‖p‖ ≤ K}, ∫ X : Torus d 1,
        Real.exp (c * ‖p‖ ^ 2) / (1 + Real.exp (symbolK m X p))))) :=
  by
  rw [I.freelim_eq m hc]
  simp only [I.momentumMeasure_evolve_free]
  exact I.tendsto_lintegral_momentumMeasure Ls hd hL hβ m Γ hΓ hK hc

end NYMomentum.Provider

end
