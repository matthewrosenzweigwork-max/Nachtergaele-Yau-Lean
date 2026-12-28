module

public import NYMomentum.Lib.H.Pure
public import NYMomentum.Lib.H.Cutoff

/-!
# The two-time property and its form along eventual sequences

`TwoTimes W ψ` is the conclusion of `lem:two` for the wave function `ψ`, for all `t, c, η`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The conclusion of `lem:two` for `ψ`. -/
@[expose] def TwoTimes (W : Interaction d R) (ψ : sector d L n) : Prop :=
  ∀ t c η : ℝ, 0 < c → 0 < η → η ≤ 1 / 4 →
    ¬ ∃ M h : ℕ → ℝ, Tendsto M atTop atTop ∧ ∀ i,
      Real.exp (-c * M i / 2) ≤ |h i| ∧ |h i| ≤ Real.exp (-η * c * M i) ∧
      ∀ s ∈ ({t, t + h i} : Set ℝ),
        highMass (sectorPropagator W n s ψ : L2 d L n) (M i) ≤
          ENNReal.ofReal (Real.exp (-c * M i) ^ 2)

/-- It suffices that the bounds hold eventually. -/
theorem TwoTimes.not_eventually {W : Interaction d R} {ψ : sector d L n} (h : TwoTimes W ψ)
    {t c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hη' : η ≤ 1 / 4) (M k : ℕ → ℝ)
    (hM : Tendsto M atTop atTop)
    (h1 : ∀ᶠ i in atTop, Real.exp (-c * M i / 2) ≤ |k i| ∧ |k i| ≤ Real.exp (-η * c * M i) ∧
      highMass (sectorPropagator W n t ψ : L2 d L n) (M i) ≤
          ENNReal.ofReal (Real.exp (-c * M i) ^ 2) ∧
      highMass (sectorPropagator W n (t + k i) ψ : L2 d L n) (M i) ≤
          ENNReal.ofReal (Real.exp (-c * M i) ^ 2)) : False := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine h t c η hc hη hη' ⟨fun i => M (i + N), fun i => k (i + N),
    hM.comp (tendsto_add_atTop_nat N), fun i => ?_⟩
  obtain ⟨h2, h3, h4, h5⟩ := hN (i + N) (Nat.le_add_left _ _)
  refine ⟨h2, h3, fun s hs => ?_⟩
  rcases hs with rfl | hs
  · exact h4
  · rw [Set.mem_singleton_iff.1 hs]; exact h5

/-- At a fixed cutoff `‖Q_M ψ‖²` is continuous in `ψ`. -/
theorem continuous_highMass (M : ℝ) : Continuous fun ψ : L2 d L n => highMass ψ M := by
  classical
  obtain ⟨T, hT, -⟩ := C.exists_multiplier (L := L)
    (fun K : Fin n → Mode d => if ∃ j, M < ‖momentum L (K j)‖ then (1 : ℂ) else 0) (C := 1)
    fun K => by split_ifs <;> simp
  have e (ψ : L2 d L n) : highMass ψ M = ENNReal.ofReal (‖T ψ‖ ^ 2) := by
    have hs := C.hasSum_norm_coeff_sq (T ψ)
    have h0 := tsum_subtype {K : Fin n → Mode d | ∃ j, M < ‖momentum L (K j)‖} (fun K =>
      ENNReal.ofReal (‖coeff ψ K‖ ^ 2))
    refine h0.trans ?_
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
    refine tsum_congr fun K => ?_
    rw [hT, Set.indicator_apply]
    by_cases hK : ∃ j, M < ‖momentum L (K j)‖
    · simp [hK]
    · simp [hK]
  simp only [e]
  exact ENNReal.continuous_ofReal.comp (T.continuous.norm.pow 2)

theorem continuous_highMass_evolve (W : Interaction d R) (ψ : sector d L n) (M : ℝ) :
    Continuous fun t => highMass (sectorPropagator W n t ψ : L2 d L n) M :=
  (continuous_highMass M).comp
    (continuous_subtypeVal.comp (continuous_sectorPropagator W ψ))

end NYMomentum.H

end
