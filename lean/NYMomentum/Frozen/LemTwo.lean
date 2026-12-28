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
public import NYMomentum.Defs.HighMass
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.SectorPropagator
public import NYMomentum.Defs.Standing
public import NYMomentum.Defs.Torus
public import NYMomentum.Provider.LemTwo

/-!
# `lem_two`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 1106-1114.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Lemma 4.3 (l. 1106-1114). Along no sequence `M → ∞` can the norm of the part of `ψ_t` at momenta
above `M` be at most `e^{-cM}` at both of two times `t`, `t + h` with `e^{-cM/2} ≤ |h| ≤ e^{-ηcM}`.
-/
theorem lem_two (W : Interaction d R) (hW : Standing W L) (hn : 2 ≤ n) (ψ : sector d L n)
    (hψ : ‖ψ‖ = 1) (t : ℝ) {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ¬ ∃ M h : ℕ → ℝ, Tendsto M atTop atTop ∧ ∀ i,
      Real.exp (-c * M i / 2) ≤ |h i| ∧ |h i| ≤ Real.exp (-η * c * M i) ∧
      ∀ s ∈ ({t, t + h i} : Set ℝ),
        highMass (sectorPropagator W n s ψ : L2 d L n) (M i) ≤
          ENNReal.ofReal (Real.exp (-c * M i) ^ 2) :=
  by exact NYMomentum.Provider.lem_two W hW hn ψ hψ t hc hη hη'

end NYMomentum

end
