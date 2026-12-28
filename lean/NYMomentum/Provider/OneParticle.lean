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
public import NYMomentum.Defs.IsOneParticle
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.I.OneParticle

/-!
# Proof of `one_particle`

The proof of `one_particle`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.Provider

variable {d : ℕ} {R : ℝ}
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Proof of `NYMomentum.one_particle`: Remark 1.5 (l. 386-389). -/
theorem one_particle (Γ : DensityMatrix d L) :
    (∃! γ : Lp ℂ 2 (volume : Measure (Torus d L)) →L[ℂ] Lp ℂ 2 (volume : Measure (Torus d L)),
      IsOneParticle Γ γ) ∧
    ∀ γ : Lp ℂ 2 (volume : Measure (Torus d L)) →L[ℂ] Lp ℂ 2 (volume : Measure (Torus d L)),
      IsOneParticle Γ γ → γ.IsPositive ∧ (1 - γ).IsPositive :=
  ⟨(I.exists_oneParticle Γ).elim fun γ h => ⟨γ, h, fun _ h' => I.oneParticle_unique h' h⟩,
    fun _ h => ⟨I.oneParticle_isPositive h, I.one_sub_oneParticle_isPositive h⟩⟩

end NYMomentum.Provider

end
