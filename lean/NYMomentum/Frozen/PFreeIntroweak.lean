module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Laplacian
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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Defs.FreeInteraction
public import NYMomentum.Defs.IsLocalGibbs
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.MultipliersScale
public import NYMomentum.Defs.Space
public import NYMomentum.Provider.PFreeIntroweak

/-!
# `p_free_introweak`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2508, 442-444.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proposition 7.1(i), "in particular" (l. 2508). Hence (1.18) holds for the free gas, for `0 < c <
β_*/2` and with a constant independent of `K`. -/
theorem p_free_introweak (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hd : 1 ≤ d)
    (hL : Tendsto Ls atTop atTop) {βs : ℝ} (hβ : 0 < βs) (m : Multipliers d 1 βs)
    (Γ : ∀ j, DensityMatrix d (Ls j))
    (hΓ : ∀ j, IsLocalGibbs hβ (freeInteraction d) (m.scale (Ls j)) (Γ j)) {c : ℝ} (hc : 0 < c)
    (hc' : c < βs / 2) :
    ∃ C : ℝ, ∀ T₀ > 0, ∀ K > 0, limsup (fun j => ⨆ t ∈ Set.Icc 0 (T₀ * Ls j), ∫⁻ p in {p | ‖p‖ ≤ K},
      ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂((Γ j).evolve (freeInteraction d) t).momentumMeasure)
        atTop ≤ ENNReal.ofReal C :=
  by exact NYMomentum.Provider.p_free_introweak Ls hd hL hβ m Γ hΓ hc hc'

end NYMomentum

end
