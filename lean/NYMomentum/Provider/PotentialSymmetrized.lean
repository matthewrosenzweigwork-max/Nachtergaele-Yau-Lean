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
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.InteractionPeriodic
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.A.Periodic
public import NYMomentum.Lib.J.Pairs

/-!
# Proof of `potential_symmetrized`

The proof of `potential_symmetrized`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.potential_symmetrized`: Section 3.1 (l. 860-864). -/
theorem potential_symmetrized {βs : ℝ} (W : Interaction d R) (m : Multipliers d L βs)
    (X : Config d L n) :
    (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, m.β (X i) * W.periodic L (X i - X j) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) := by
  have hs : ∀ i j, W.periodic L (X i - X j) = W.periodic L (X j - X i) := fun i j => by
    rw [← NYMomentum.A.periodic_neg, neg_sub]
  have h := NYMomentum.J.two_mul_sum_Ioi
    (fun i j => (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j))
    fun i j => by rw [hs i j, add_comm]
  have h1 : ∑ i, ∑ j ∈ Finset.univ.erase i, m.β (X i) * W.periodic L (X i - X j) =
      (∑ i, ∑ j, m.β (X i) * W.periodic L (X i - X j)) -
        ∑ i, m.β (X i) * W.periodic L (X i - X i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_erase_eq_sub (Finset.mem_univ i)
  have h2 : ∑ i, ∑ j, (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) =
      ∑ i, ∑ j, m.β (X i) * W.periodic L (X i - X j) := by
    have h3 : ∑ i, ∑ j, m.β (X j) * W.periodic L (X i - X j) =
        ∑ i, ∑ j, m.β (X i) * W.periodic L (X i - X j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
    simp_rw [add_div, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div, ← Finset.sum_div, h3]
    ring
  have h4 : ∑ i, (m.β (X i) + m.β (X i)) / 2 * W.periodic L (X i - X i) =
      ∑ i, m.β (X i) * W.periodic L (X i - X i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h2, h4] at h
  rw [h1]
  linarith

end NYMomentum.Provider

end
