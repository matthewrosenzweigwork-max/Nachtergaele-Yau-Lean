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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.FreeInteraction
public import NYMomentum.Defs.HomK
public import NYMomentum.Defs.IsGrandCanonical
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Occupation
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.IsSelfAdjointHomK
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Provider.FreeIndependent

/-!
# `free_independent`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2482.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 7 (l. 2482). In the homogeneous free gas the occupation numbers are independent. -/
theorem free_independent (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d)
    (Γ : DensityMatrix d L)
    (hΓ : IsGrandCanonical (homK (freeInteraction d) L β μ α) (isSelfAdjoint_homK _ L hβ μ α) Γ)
    (S : Finset (Mode d)) :
    (ContinuousLinearMap.trace (Γ.op ∘L (S.toList.map (occupation L)).prod)).re =
      ∏ k ∈ S, Γ.N k :=
  by exact NYMomentum.Provider.free_independent hd hβ μ α Γ hΓ S

end NYMomentum

end
