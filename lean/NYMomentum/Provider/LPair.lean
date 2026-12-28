module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Dist
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.InteractionPeriodic
public import NYMomentum.Defs.IsAnalytic
public import NYMomentum.Defs.Marginal
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Standing
public import NYMomentum.Defs.Test
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.MarginalMem
public import NYMomentum.Support.MulMemTest
public import NYMomentum.Lib.G.LPairMain

/-!
# Proof of `l_pair`

The proof of `l_pair`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.l_pair`: Lemma 2.2 (l. 711-719). -/
theorem l_pair {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (hW : Standing W L) (hn : 2 ≤ n)
    (m : Multipliers d L βs) (q : Dist d L 1) (D F : Config d L n → ℂ)
    (hD : IsAnalytic D) (hF : IsAnalytic F)
    (h : ∀ φ (hφ : φ ∈ Test d L n),
      ∑ j, q.toFun ⟨marginal j (D * φ), marginal_mem j (mul_mem_test hD hφ)⟩
        + ∫ X, ((∑ i, ∑ j ∈ Finset.Ioi i, (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) : ℝ)
            : ℂ) * (D X * φ X) = ∫ X, F X * φ X) :
    D = 0 :=
  G.lPair hβ W hW hn m q D F hD hF h

end NYMomentum.Provider

end
