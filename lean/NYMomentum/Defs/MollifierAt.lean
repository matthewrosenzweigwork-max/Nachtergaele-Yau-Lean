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
public import NYMomentum.Defs.Mollifier
public import NYMomentum.Defs.Space

/-!
# `Mollifier.at`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- `x ↦ η^{-d} φ((x - z)/η)`. -/
def Mollifier.at (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (z : Space d) : Cc d :=
  ⟨fun x => (((η.1 ^ d)⁻¹ * φ.toFun (η.1⁻¹ • (x - z)) : ℝ) : ℂ), ⟨by
    refine Complex.continuous_ofReal.comp (continuous_const.mul (φ.smooth.continuous.comp ?_))
    fun_prop, by
    have h : HasCompactSupport fun x => φ.toFun (η.1⁻¹ • (x - z)) := by
      have e : (fun x : Space d => φ.toFun (η.1⁻¹ • (x - z))) =
          φ.toFun ∘ ((Homeomorph.subRight z).trans (Homeomorph.smulOfNeZero η.1⁻¹ (inv_ne_zero η.2.ne'))) := rfl
      rw [e]; exact φ.compact.comp_homeomorph _
    exact (h.mul_left).comp_left Complex.ofReal_zero⟩⟩

end NYMomentum

end
