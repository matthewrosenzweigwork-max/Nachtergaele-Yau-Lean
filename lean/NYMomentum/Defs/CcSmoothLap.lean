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
public import NYMomentum.Defs.Cc
public import NYMomentum.Defs.CcSmooth
public import NYMomentum.Defs.Space

/-!
# `CcSmooth.lap`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- The Laplacian `Δf`, as a function of compact support. -/
def CcSmooth.lap (f : CcSmooth d) : Cc d := ⟨Laplacian.laplacian f.1, ⟨by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have h : Continuous (iteratedFDeriv ℝ 2 f.1) :=
      (f.2.1.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).continuous_iteratedFDeriv le_rfl
    exact continuous_finsetSum _ fun i _ => h.eval_const _, by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine (f.2.2.iteratedFDeriv (𝕜 := ℝ) 2).mono fun x hx => ?_
    by_contra h0
    exact hx (by simp [Function.notMem_support.mp h0])⟩⟩

end NYMomentum

end
