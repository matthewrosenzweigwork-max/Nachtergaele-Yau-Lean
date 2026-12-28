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
public import NYMomentum.Defs.Annihilation
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.PlaneWave1
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.MemLpPlaneWave1
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Provider.CurrentOffdiagonal

/-!
# `current_offdiagonal`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2812.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Section 7.3 (l. 2812). The terms with `p ≠ q` can contribute: an example with a nonzero sum. -/
theorem current_offdiagonal (hd : 1 ≤ d) : ∃ (Γ : DensityMatrix d L) (g : Torus d L → ℂ) (i : Fin d)
    (S : Finset (Mode d)),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin d → ℝ => g fun i => (x i : AddCircle L)) ∧
    ∑ p ∈ S, ∑ q ∈ S.erase p, (((momentum L p).ofLp i * ‖momentum L q‖ ^ 2 : ℝ) : ℂ) *
        (((L ^ d)⁻¹ : ℂ) * ∫ x : Torus d L, g x * ∏ i, AddCircle.fourier (q i - p i) (x i)) *
        ContinuousLinearMap.trace (Γ.op ∘L
          (annihilation (memLp_planeWave1 (L := L) p).toLp).adjoint ∘L
            annihilation (memLp_planeWave1 (L := L) q).toLp) ≠ 0 :=
  by exact NYMomentum.Provider.current_offdiagonal hd

end NYMomentum

end
