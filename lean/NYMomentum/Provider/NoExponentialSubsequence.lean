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
public import NYMomentum.Defs.DensityMatrixAveragedMeasure
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.TightDense
public import NYMomentum.Frozen.CutoffLiminf
public import NYMomentum.Lib.F.WeakLimit

/-!
# Proof of `no_exponential_subsequence`

The proof of `no_exponential_subsequence`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)] {W : Interaction d R} {Γ : ∀ j, DensityMatrix d (Ls j)} {t₀ τ : ℕ → ℝ}

/-- Proof of `NYMomentum.no_exponential_subsequence`: Section 7.3 (l. 2765-2766). -/
theorem no_exponential_subsequence (s : ℕ → ℕ) (hs : StrictMono s)
    (hd : 1 ≤ d := by assumption) (hW : W.toFun ≠ 0 := by assumption) (hL : Tendsto Ls atTop atTop := by assumption)
    (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j := by assumption)
    (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j) := by assumption) :
    ¬ ∃ (C b : ℝ) (M : ℕ → ℝ), 0 < C ∧ 0 < b ∧ Tendsto M atTop atTop ∧
      ∀ i, limsup (fun j => (Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j)) {p | M i < ‖p‖}) atTop ≤
        ENNReal.ofReal (C * Real.exp (-b * M i)) := by
  rintro ⟨C, b, M, hC, hb, hM, hle⟩
  have h' : TightDense fun j => (Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j)) :=
    F.tightDense_comp (μ := fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) h hs
  obtain ⟨t, ht, ν, hν, hw⟩ := F.exists_weak_limit h'
  have hblow := NYMomentum.cutoff_liminf Ls hd W hW hL Γ t₀ τ hτ h (fun j => s (t j)) (hs.comp ht) ν hw b hb
  have hbound : ∀ i, ENNReal.ofReal (Real.exp (b * M i)) *
      liminf (fun j => (Γ (s (t j))).averagedMeasure W (t₀ (s (t j))) (τ (s (t j))) {p | M i < ‖p‖}) atTop ≤
        ENNReal.ofReal C := by
    intro i
    let u : ℕ → ℝ≥0∞ := fun j => (Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j)) {p | M i < ‖p‖}
    have hmap : map t atTop ≤ atTop := ht.tendsto_atTop
    have h1 : liminf (u ∘ t) atTop ≤ limsup u atTop :=
      (liminf_le_limsup (u := u ∘ t) (f := atTop)).trans (limsup_le_limsup_of_le (u := u) hmap)
    calc _ ≤ ENNReal.ofReal (Real.exp (b * M i)) * ENNReal.ofReal (C * Real.exp (-b * M i)) := by
          gcongr
          exact h1.trans (hle i)
      _ = ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add,
            neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
  have hcontra := le_of_tendsto' (hblow.comp hM) hbound
  exact absurd (top_le_iff.1 hcontra) ENNReal.ofReal_ne_top

end NYMomentum.Provider

end
