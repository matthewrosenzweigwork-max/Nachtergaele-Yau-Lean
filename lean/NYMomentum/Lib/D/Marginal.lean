module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
public import NYMomentum.Defs.Marginal
public import NYMomentum.Defs.Test
public import NYMomentum.Lib.D.Box

/-!
# Smoothness of marginals

The marginal of a smooth function on `Λⁿ` is smooth on `Λ`.
-/

open MeasureTheory Topology

public section

namespace NYMomentum.D

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The lift of a marginal is an integral of the lift over the fundamental box. -/
theorem lift_marginal (j : Fin n) {φ : Config d L n → ℂ} (hφ : Continuous φ)
    (x : Fin 1 → Fin d → ℝ) :
    lift (marginal j φ) x = (((L ^ d)⁻¹ : ℝ) : ℂ) *
      ∫ y in box d L n, lift φ (Function.update y j (x 0)) := by
  have hu : ∀ y : Fin n → Fin d → ℝ,
      cover d L n (Function.update y j (x 0))
        = Function.update (cover d L n y) j (fun i => (x 0 i : AddCircle L)) := by
    intro y
    funext k
    by_cases hk : k = j
    · subst hk
      funext i
      simp [cover]
    · funext i
      simp [cover, hk]
  have hc : Continuous fun Y : Config d L n =>
      φ (Function.update Y j (fun i => (x 0 i : AddCircle L))) :=
    hφ.comp (continuous_id.update j continuous_const)
  change (((L ^ d)⁻¹ : ℝ) : ℂ) * ∫ Y : Config d L n,
      φ (Function.update Y j (fun i => (x 0 i : AddCircle L))) = _
  rw [integral_eq_setIntegral_box hc]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  rw [lift_eq_comp_cover, lift_eq_comp_cover]
  simp only [Function.comp_apply, hu]

/-- The marginal of a smooth function is smooth. -/
theorem marginal_mem_test (j : Fin n) {φ : Config d L n → ℂ} (h : φ ∈ Test d L n) :
    marginal j φ ∈ Test d L 1 := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift φ) := h
  have hc : Continuous φ := continuous_of_continuous_lift hs.continuous
  change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift (marginal j φ))
  rw [funext (lift_marginal j hc)]
  refine contDiff_const.mul ?_
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) => lift φ (Function.update p.2 j p.1)) := by
    refine hs.comp (contDiff_pi.2 fun k => ?_)
    by_cases hk : k = j
    · subst hk
      simpa using contDiff_fst
    · simp only [ne_eq, hk, not_false_eq_true, Function.update_of_ne]
      exact (contDiff_apply ℝ (fun _ : Fin n => Fin d → ℝ) k).comp contDiff_snd
  have hI : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun a : Fin d → ℝ => ∫ y in box d L n, lift φ (Function.update y j a)) Set.univ :=
    convex_univ.contDiffOn_setIntegral_of_contDiffOn (W := Set.univ) uniqueDiffOn_univ
      uniqueDiffOn_univ hF.contDiffOn (isCompact_box d L n) (isCompact_box d L n).measure_lt_top.ne
      (Set.subset_univ _)
  exact (contDiffOn_univ.1 hI).comp (contDiff_apply ℝ (fun _ : Fin 1 => Fin d → ℝ) 0)

end NYMomentum.D

end
