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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixGaussian
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsGrandCanonical
public import NYMomentum.Defs.LocalK
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Support.IsSelfAdjointLocalK
public import NYMomentum.Lib.G.MainII

/-!
# Proof of `c_NY_local`

The proof of `c_NY_local`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Proof of `NYMomentum.c_NY_local`: Corollary 1.2, last sentence of the proof (l. 305-307). -/
theorem c_NY_local {βs : ℝ} (hβ : 0 < βs) (W : Interaction 3 R) (hI : AssumptionI W)
    (hL : 2 * R < L) (m : Multipliers 3 L βs) (Γ : DensityMatrix 3 L)
    (h : IsGrandCanonical (localK W m) (isSelfAdjoint_localK hβ W m) Γ) {c : ℝ} (hc : 0 < c) :
    Γ.gaussian c = ∞ :=
  G.gaussian_eq_top_of_localGibbs hβ W hI hL m Γ h hc

end NYMomentum.Provider

end
