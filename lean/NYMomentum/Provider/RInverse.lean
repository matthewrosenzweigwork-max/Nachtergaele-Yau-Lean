module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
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
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsPartition
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.MultipliersScale
public import NYMomentum.Defs.MultipliersVariation
public import NYMomentum.Defs.Space
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.M.InverseMap

/-!
# Proof of `r_inverse`

The proof of `r_inverse`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)]

/-- Proof of `NYMomentum.r_inverse`: Remark 6.3 (l. 2423-2452). -/
theorem r_inverse (W : Interaction 3 R) (U : Set (ℝ × Space 3 × ℝ)) (hU : IsOpen U)
    (hpos : ∀ l ∈ U, 0 < l.2.2) (ψ : ℝ × Space 3 × ℝ → ℝ)
    (hψ : ∀ l (hl : l ∈ U), ∀ ε > 0, ∃ L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], L₀ ≤ L → ∃ Z,
      IsPartition W L l.1 l.2.1 (hpos l hl) Z ∧ |(L ^ 3)⁻¹ * Real.log Z - ψ l| < ε)
    (G : ℝ × Space 3 × ℝ → ℝ × Space 3 × ℝ)
    (hG : ∀ l ∈ U, HasLineDerivAt ℝ ψ (G l).1 l (1, 0, 0) ∧
      (∀ i, HasLineDerivAt ℝ ψ ((G l).2.1 i) l (0, EuclideanSpace.single i 1, 0)) ∧
      HasLineDerivAt ℝ ψ (-(G l).2.2) l (0, 0, 1))
    (hc : ContinuousOn G U) (hinj : Set.InjOn G U) (u : Torus 3 1 → ℝ × Space 3 × ℝ)
    (hu : Continuous u) (huG : ∀ x, u x ∈ G '' U) :
    (∃ g : ℝ × Space 3 × ℝ → ℝ × Space 3 × ℝ, ContinuousOn g (G '' U) ∧ ∀ l ∈ U, g (G l) = l) ∧
    ∃ l : Torus 3 1 → ℝ × Space 3 × ℝ, Continuous l ∧ (∀ x, l x ∈ U ∧ G (l x) = u x) ∧
      ∃ βs > 0, ∃ m : Multipliers 3 1 βs, (∀ x, l x = (m.ζ x, m.ξ x, m.β x)) ∧
        ∀ (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)], Tendsto Ls atTop atTop →
          Tendsto (fun j => (m.scale (Ls j)).variation R) atTop (𝓝 0) :=
  NYMomentum.M.r_inverse W U hU hpos ψ hψ G hG hinj u hu huG

end NYMomentum.Provider

end
