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
public import NYMomentum.Lib.G.WeakEquationAllTests

/-!
# Proof of `weak_equation_all_tests`

The proof of `weak_equation_all_tests`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.weak_equation_all_tests`: Section 3.1 (l. 895-898). -/
theorem weak_equation_all_tests {βs : ℝ} {W : Interaction d R} {m : Multipliers d L βs}
    {ψ g : sector d L n} {Dψ : Fin n → Fin d → L2 d L n} {χ : L2 d L n}
    {Dχ : Fin n → Fin d → L2 d L n} (hβ : 0 < βs := by assumption)
    (h : (ψ, g) ∈ (localK W m n).graph := by assumption)
    (hD : IsMomentum (ψ : L2 d L n) Dψ := by assumption)
    (hχ : IsMomentum χ Dχ := by assumption) :
    localForm W m χ (ψ : L2 d L n) Dχ Dψ = ⟪χ, (g : L2 d L n)⟫_ℂ :=
  G.weak_equation_all_tests hβ W m ψ g h Dψ hD χ Dχ hχ

end NYMomentum.Provider

end
