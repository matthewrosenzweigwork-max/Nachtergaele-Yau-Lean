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
public import NYMomentum.Defs.AssumptionI
public import NYMomentum.Defs.Decomposition
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Standing

/-!
# Proof of `assumptionI_standing`

The proof of `assumptionI_standing`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Proof of `NYMomentum.assumptionI_standing`: Section 1.1 (l. 250-256). -/
theorem assumptionI_standing (W : Interaction 3 R) (hI : AssumptionI W) (hL : 2 * R < L) :
    (∀ D : Decomposition W, D.W₀ 0 ≤ W.toFun 0) ∧ 0 < W.toFun 0 ∧ Standing W L := by
  have h1 : ∀ D : Decomposition W, D.W₀ 0 ≤ W.toFun 0 := by
    intro D
    have h : 0 ≤ D.W₁ 0 := by
      have h := (D.posDef 1 fun _ => 0).diag_nonneg (i := 0)
      simpa using h
    rw [D.sum_eq]
    exact le_add_of_nonneg_right h
  obtain ⟨D⟩ := hI.decomp
  have h2 : 0 < W.toFun 0 := D.pos_zero.trans_le (h1 D)
  exact ⟨h1, h2, ⟨by norm_num, fun h => h2.ne' (congrFun h 0), hL⟩⟩

end NYMomentum.Provider

end
