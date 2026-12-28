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
public import NYMomentum.Defs.CutBlowUp
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixAvgWord
public import NYMomentum.Defs.DensityMatrixMomentumMeasure
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.LimitsBlowUp
public import NYMomentum.Defs.Mollifier
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.StaticEquation
public import NYMomentum.Defs.TightDense
public import NYMomentum.Defs.Word
public import NYMomentum.Provider.RStatic

/-!
# `r_static`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 1906-1914.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- Remark 5.2 (l. 1906-1914). The conclusions of Theorem 5.1 hold for states at a single time, if
every limit state satisfies the static equation `K + B + J = 0`. -/
theorem r_static (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (Ls : ℕ → ℝ)
    [∀ j, Fact (0 < Ls j)] (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j))
    (h : TightDense fun j => (Γ j).momentumMeasure) (φ : Mollifier d)
    (hlim : ∀ (s : ℕ → ℕ) (θ : Word d → ℂ), StrictMono s →
      (∀ w, Tendsto (fun j => (Γ (s j)).avgWord w) atTop (𝓝 (θ w))) → StaticEquation θ W φ) :
    LimitsBlowUp (fun j => (Γ j).momentumMeasure) ∧ CutBlowUp (fun j => (Γ j).momentumMeasure) :=
  by exact NYMomentum.Provider.r_static hd W hW Ls hL Γ h φ hlim

end NYMomentum

end
