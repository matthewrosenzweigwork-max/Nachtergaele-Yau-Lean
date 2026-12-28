module

public import NYMomentum.Lib.L.Average
public import NYMomentum.Lib.L.Energy

/-!
# General initial data (tex 2070-2076)

Conservation of energy and particle number with stability bounds the kinetic energy density at all times.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.L

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- (e:conserved). -/
theorem energy_conserved (W : Interaction d R) (hL : 2 * R < L) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) (Γ : DensityMatrix d L) (t : ℝ) :
    ENNReal.ofReal (L ^ d) * (Γ.evolve W t).kineticDensity ≤
        (Γ.evolve W t).expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) ∧
      (Γ.evolve W t).expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) =
        Γ.expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) :=
  ⟨kinetic_le_expect W hL hB hS _, expect_evolve W B Γ t⟩

/-- The kinetic energy density at all times. -/
theorem kineticDensity_evolve_le (W : Interaction d R) (hL : 2 * R < L) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) (Γ : DensityMatrix d L) {C : ℝ}
    (hH : Γ.expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) ≤
      ENNReal.ofReal (C * L ^ d)) (t : ℝ) :
    (Γ.evolve W t).kineticDensity ≤ ENNReal.ofReal C := by
  have hV : 0 < L ^ d := pow_pos Fact.out d
  obtain ⟨h1, h2⟩ := energy_conserved W hL hB hS Γ t
  have h3 := h1.trans (h2.trans_le hH)
  rw [mul_comm C, ENNReal.ofReal_mul hV.le] at h3
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hV).ne' ENNReal.ofReal_ne_top).1 h3

/-- The averaged measures of general data are tight with a mass bounded below. -/
theorem tightDense_general (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (W : Interaction d R) {B : ℝ}
    (hB : 0 ≤ B) (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j))
    (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j)) {c C : ℝ} (hc : 0 < c)
    (hN : ∀ j, ENNReal.ofReal c ≤ (Γ j).density ∧ (Γ j).density ≤ ENNReal.ofReal C)
    (hH : ∀ j, (Γ j).expect (homK W (Ls j) 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) ≤
      ENNReal.ofReal (C * Ls j ^ d))
    (t₀ τ : ℕ → ℝ) (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j) :
    TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j) := by
  refine tightDense_averaged (C := C) Ls Γ W t₀ τ hc hτ ?_
  filter_upwards [hL.eventually_gt_atTop (2 * R)] with j hj
  exact ⟨(hN j).1, (hN j).2, kineticDensity_evolve_le W hj hB hS (Γ j) (hH j)⟩

end NYMomentum.L

end
