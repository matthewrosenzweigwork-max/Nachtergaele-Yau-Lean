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
public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.DensityMatrixExpect
public import NYMomentum.Defs.DensityMatrixKineticDensity
public import NYMomentum.Defs.HomK
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.Space
public import NYMomentum.Support.IsSelfAdjointHomK
public import NYMomentum.Lib.L.Data

/-!
# Proof of `e_conserved`

The proof of `e_conserved`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.e_conserved`: (6.13) (l. 2072-2075). -/
theorem e_conserved (W : Interaction d R) (hL : 2 * R < L) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) (Γ : DensityMatrix d L) (t : ℝ) :
    ENNReal.ofReal (L ^ d) * (Γ.evolve W t).kineticDensity ≤
        (Γ.evolve W t).expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) ∧
      (Γ.evolve W t).expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) =
        Γ.expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) :=
  NYMomentum.L.energy_conserved W hL hB hS Γ t

end NYMomentum.Provider

end
