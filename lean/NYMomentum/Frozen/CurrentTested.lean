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
public import NYMomentum.Defs.GradField
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.LapField
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.PlaneWave1
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.MemLpPlaneWave1
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Provider.CurrentTested

/-!
# `current_tested`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 2805-2811.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Section 7.3 (l. 2805-2811). The current tested against a smooth function `g`, for finitely many
modes. -/
theorem current_tested (Γ : DensityMatrix d L) (S : Finset (Mode d)) (i : Fin d) (g : Torus d L → ℂ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin d → ℝ => g fun i => (x i : AddCircle L)) :
    ∫ x : Torus d L, g x * ContinuousLinearMap.trace
        (Γ.op ∘L (gradField L S 1 i x).adjoint ∘L lapField L S 1 x) =
      Complex.I * ∑ p ∈ S, ∑ q ∈ S, (((momentum L p).ofLp i * ‖momentum L q‖ ^ 2 : ℝ) : ℂ) *
        (((L ^ d)⁻¹ : ℂ) * ∫ x : Torus d L, g x * ∏ i, AddCircle.fourier (q i - p i) (x i)) *
        ContinuousLinearMap.trace (Γ.op ∘L
          (annihilation (memLp_planeWave1 (L := L) p).toLp).adjoint ∘L
            annihilation (memLp_planeWave1 (L := L) q).toLp) :=
  by exact NYMomentum.Provider.current_tested Γ S i g hg

end NYMomentum

end
