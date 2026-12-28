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
public import NYMomentum.Defs.Interaction
public import NYMomentum.Defs.IsNegExp
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.LocalK
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Lib.C.Peierls
public import NYMomentum.Support.IsSelfAdjointLocalK
public import NYMomentum.Support.SectorClosed

/-!
# Proof of `trace_localK`

The proof of `trace_localK`, from the results in `NYMomentum/Lib`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.Provider

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Proof of `NYMomentum.trace_localK`: Section 3.1 (l. 889-893). -/
theorem trace_localK {βs : ℝ} (hd : 1 ≤ d) (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) (n : ℕ) :
    ∃ B : sector d L n →L[ℂ] sector d L n, IsNegExp _ (isSelfAdjoint_localK hβ W m n) B ∧
      0 < B.positiveTrace ∧ B.positiveTrace < ∞ :=
  by
  obtain ⟨C₀, hlow, κ, b, hB⟩ := C.exists_trace_bound hβ W m n (isSelfAdjoint_localK hβ W m n)
  obtain ⟨B, h⟩ := C.exists_isNegExp (isSelfAdjoint_localK hβ W m n) hlow
  have hcr : (localK W m n).HasCompactResolvent := by
    rw [C.localK_eq_formOp]; exact C.hasCompactResolvent_formOp hβ W m n
  obtain ⟨κ', b', lam, hb'⟩ := (isSelfAdjoint_localK hβ W m
    n).exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcr
  refine ⟨B, h, ?_, (hB B h).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (C.gaussWeight_lt_top b (by positivity)))⟩
  obtain ⟨ψ, hψ⟩ := C.exists_sector_ne_zero hd L n
  obtain ⟨k⟩ : Nonempty κ' := by
    by_contra hκ
    rw [not_nonempty_iff] at hκ
    refine hψ (b'.repr.injective (lp.ext (funext fun k => hκ.elim k)))
  rw [C.positiveTrace_isNegExp (isSelfAdjoint_localK hβ W m n) hlow h b' lam hb']
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos (-lam k))).trans_le
    (le_tsum (fun k => ENNReal.ofReal (Real.exp (-lam k))) k)

end NYMomentum.Provider

end
