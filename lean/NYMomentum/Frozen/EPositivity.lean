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
public import NYMomentum.Defs.DensityMatrixM
public import NYMomentum.Defs.ExpNormSq
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Mode
public import NYMomentum.Defs.Momentum
public import NYMomentum.Defs.Occupation
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.SectorProj
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.SectorClosed
public import NYMomentum.Provider.EPositivity

/-!
# `e_positivity`

Source: `paper/NY_Momentum_20261227_1317_MST.tex`, lines 653-659.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- (2.2) (l. 653-659). `L^d M_a(Γ)` is the sum of the contributions of all `n`-particle blocks, and
is at least `∑_k r_k ‖ψ_k‖²_{a,n}` for the eigenbasis of a block, zero eigenvalues omitted. -/
theorem e_positivity {a : ℝ} (ha : 0 < a) (Γ : DensityMatrix d L) :
    ENNReal.ofReal (L ^ d) * Γ.M a = ∑' m : ℕ, ∑' k : Mode d,
        ENNReal.ofReal (Real.exp (a * ‖momentum L k‖) * (ContinuousLinearMap.trace
          ((sectorProj d L {m} ∘L Γ.op ∘L sectorProj d L {m}) ∘L occupation L k)).re) ∧
    ∀ (n : ℕ) (ι : Type) (r : ι → ℝ) (v : ι → sector d L n), (∀ i, 0 < r i) → Orthonormal ℂ v →
      (∀ φ χ : sector d L n, HasSum (fun i => (r i : ℂ) * (⟪φ, v i⟫_ℂ * ⟪v i, χ⟫_ℂ))
        ⟪φ, Γ.op (lp.single 2 n χ) n⟫_ℂ) →
      ∑' i, ENNReal.ofReal (r i) * expNormSq a (v i : L2 d L n) ≤ ENNReal.ofReal (L ^ d) * Γ.M a :=
  by exact NYMomentum.Provider.e_positivity ha Γ

end NYMomentum

end
