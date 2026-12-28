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
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixTail
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsPure
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Provider.RSparseUncountable

/-!
# `r_sparse_uncountable`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 366-379, 1325-1344.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Remark 1.4 and the end of Section 4 (l. 366-369, 1325-1344). There is a state of `n ≥ 2`
particles for which the times where (1.14) fails for every `b` contain a dense `G_δ` set and are
uncountable. -/
theorem r_sparse_uncountable (hd : 1 ≤ d) (W : Interaction d R) (hn : 2 ≤ n) :
    ∃ (ψ : sector d L n) (Γ : DensityMatrix d L), ‖ψ‖ = 1 ∧ IsPure Γ n ψ ∧
      (∃ G : Set ℝ, IsGδ G ∧ Dense G ∧ (∀ q : ℚ, (q : ℝ) ∈ G) ∧
        (∀ t, t ∈ G ↔ ∃ᶠ m : ℕ in atTop,
          (Γ.evolve W t).tail m < ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2))) ∧
        ∀ t ∈ G, ∀ b > 0, liminf (fun M : ℝ =>
        ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop = 0) ∧
      ¬ {t : ℝ | ∀ b > 0, liminf (fun M : ℝ =>
        ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop = 0}.Countable :=
  by exact NYMomentum.Provider.r_sparse_uncountable hd W hn

end NYMomentum

end
