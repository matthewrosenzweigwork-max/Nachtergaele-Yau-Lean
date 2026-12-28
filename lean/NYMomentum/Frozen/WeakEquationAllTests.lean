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
public import NYMomentum.Defs.IsMomentum
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.LocalForm
public import NYMomentum.Defs.LocalK
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Provider.WeakEquationAllTests

/-!
# `weak_equation_all_tests`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 895-898.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 3.1 (l. 895-898). The weak equation for `K_n` holds against all test functions, not only
the antisymmetric ones. -/
theorem weak_equation_all_tests {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) (ψ g : sector d L n) (h : (ψ, g) ∈ (localK W m n).graph)
    (Dψ) (hD : IsMomentum (ψ : L2 d L n) Dψ) (χ : L2 d L n) (Dχ) (hχ : IsMomentum χ Dχ) :
    localForm W m χ (ψ : L2 d L n) Dχ Dψ = ⟪χ, (g : L2 d L n)⟫_ℂ :=
  by exact NYMomentum.Provider.weak_equation_all_tests

end NYMomentum

end
