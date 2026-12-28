module

public import NYMomentum.Lib.I.FreeRigid

/-!
# The bump example (tex 2656-2674)

The limits of the truncated Gaussian moments are finite, while the moments of the approximants are
infinite.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {βs : ℝ}

/-- The covering of the torus. -/
theorem isOpenQuotientMap_torus (d : ℕ) :
    IsOpenQuotientMap fun (x : Fin d → ℝ) (i : Fin d) => (x i : AddCircle (1 : ℝ)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

/-- A function on the torus with continuous lift is continuous. -/
theorem continuous_of_lift {Y : Type*} [TopologicalSpace Y] {g : Torus d 1 → Y}
    (h : Continuous fun x : Fin d → ℝ => g fun i => (x i : AddCircle (1 : ℝ))) : Continuous g :=
  (isOpenQuotientMap_torus d).isQuotientMap.continuous_iff.2 h

/-- The truncated integrals converge as the cutoff is removed. -/
theorem tendsto_lintegral_ball (F : Space d → ℝ≥0∞) :
    Tendsto (fun K : ℝ => ∫⁻ p in {p : Space d | ‖p‖ ≤ K}, F p) atTop (𝓝 (∫⁻ p, F p)) := by
  have hs (K : ℝ) : MeasurableSet {p : Space d | ‖p‖ ≤ K} :=
    measurableSet_le measurable_norm measurable_const
  have h1 (K : ℝ) : ∫⁻ p in {p : Space d | ‖p‖ ≤ K}, F p =
      (volume.withDensity F) {p : Space d | ‖p‖ ≤ K} := (withDensity_apply _ (hs K)).symm
  have h2 : ∫⁻ p, F p = (volume.withDensity F) (⋃ K : ℝ, {p : Space d | ‖p‖ ≤ K}) := by
    have : (⋃ K : ℝ, {p : Space d | ‖p‖ ≤ K}) = Set.univ :=
      Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ⟨‖p‖, le_refl ‖p‖⟩
    rw [this, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [h1]
  rw [h2]
  exact tendsto_measure_iUnion_atTop fun K K' h p hp => le_trans (show ‖p‖ ≤ K from hp) h

/-- A Gaussian moment dominates an exponential moment. -/
theorem M_lt_top_of_gaussian (Γ : DensityMatrix d L) {a c : ℝ} (hc : 0 < c)
    (h : Γ.gaussian c < ∞) : Γ.M a < ∞ := by
  have h1 : Γ.M a ≤ ENNReal.ofReal (Real.exp (a ^ 2 / (4 * c))) * Γ.gaussian c := by
    rw [DensityMatrix.M, DensityMatrix.gaussian, mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.tsum_mul_left]
    refine _root_.tsum_le_tsum fun k => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (N_nonneg Γ k))
    have h2 : a ^ 2 / (4 * c) + c * ‖momentum L k‖ ^ 2 - a * ‖momentum L k‖ =
        (a - 2 * c * ‖momentum L k‖) ^ 2 / (4 * c) := by field_simp; ring
    have h3 : 0 ≤ (a - 2 * c * ‖momentum L k‖) ^ 2 / (4 * c) := by positivity
    linarith
  exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

/-- All exponential moments are infinite if `ζ` vanishes on an open set but not identically. -/
theorem M_eq_top_of_bump (hd : 1 ≤ d) (hβ : 0 < βs) (m : Multipliers d 1 βs)
    (hs : Continuous m.ζ) (h0 : m.ζ ≠ 0)
    (hU : ∃ U : Set (Torus d 1), IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, m.ζ x = 0)
    (Γ : DensityMatrix d L) (hΓ : IsLocalGibbs hβ (freeInteraction d) (m.scale L) Γ) {a : ℝ}
    (ha : 0 < a) : Γ.M a = ∞ := by
  by_contra hM
  obtain ⟨U, hUo, hne, hz⟩ := hU
  have hM' : (Γ.evolve (freeInteraction d) 0).M a < ∞ := by
    rw [M_evolve_free]; exact lt_top_iff_ne_top.2 hM
  have h1 := (free_rigid hd hβ m Γ hΓ ha hM' hUo hne).1 0
    ((ae_restrict_iff' hUo.measurableSet).2 (.of_forall hz))
  exact h0 ((hs.ae_eq_iff_eq volume continuous_zero).1 h1)

end NYMomentum.I

end
