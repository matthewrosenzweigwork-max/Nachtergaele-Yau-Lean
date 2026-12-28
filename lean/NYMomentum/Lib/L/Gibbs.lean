module

public import NYMomentum.Defs.InteractionStable
public import NYMomentum.Frozen.TLarge
public import NYMomentum.Lib.L.Stationary

/-!
# Gibbs states with constant parameters (tex 1945-1976)

Existence, bounds on the density and the kinetic energy, stationarity, and the theorem on large momenta with the
time interval `[0, 1]`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.L

variable {d : ℕ} {R : ℝ}

theorem bddBy_constM (L : ℝ) [Fact (0 < L)] (β μ : ℝ) (α : Space d) :
    BddBy (I.constM L β μ α) (max |β * μ| (max ‖β • α‖ |β|)) :=
  .of_forall fun _ => ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- Stationary states with bounded density and kinetic energy. -/
theorem blowUp_of_stationary (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hd : 1 ≤ d) (W : Interaction d R)
    (hW : W.toFun ≠ 0) (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j))
    (hs : ∀ j t, (Γ j).evolve W t = Γ j) {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ j in atTop, ENNReal.ofReal c ≤ (Γ j).density ∧ (Γ j).density ≤ ENNReal.ofReal C ∧
      (Γ j).kineticDensity ≤ ENNReal.ofReal C) :
    LimitsBlowUp (fun j => (Γ j).momentumMeasure) ∧ CutBlowUp (fun j => (Γ j).momentumMeasure) := by
  have hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ (fun _ : ℕ => (1 : ℝ)) j :=
    ⟨1, one_pos, .of_forall fun _ => le_rfl⟩
  have h1 : TightDense fun j => (Γ j).averagedMeasure W ((fun _ => 0) j) ((fun _ => 1) j) := by
    refine tightDense_averaged (C := C) Ls Γ W (fun _ => 0) (fun _ => 1) hc hτ ?_
    filter_upwards [h] with j hj
    exact ⟨hj.1, hj.2.1, fun t => by rw [hs j t]; exact hj.2.2⟩
  have h2 := t_large Ls hd W hW hL Γ (fun _ => 0) (fun _ => 1) hτ h1
  have h3 : (fun j => (Γ j).averagedMeasure W ((fun _ => 0) j) ((fun _ => 1) j)) =
      fun j => (Γ j).momentumMeasure :=
    funext fun j => averagedMeasure_of_stationary (Γ j) W (hs j) 0 one_pos
  rw [h3] at h2
  exact ⟨h2.1, h2.2.1⟩

/-- Grand-canonical states. -/
theorem gibbs_grand (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hd : 1 ≤ d) (W : Interaction d R)
    (hW : W.toFun ≠ 0) (hS : W.Stable) (hL : Tendsto Ls atTop atTop) (hR : ∀ j, 2 * R < Ls j)
    {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) :
    (∀ j, ∃ Γ, IsGrandCanonical (homK W (Ls j) β μ α) (isSelfAdjoint_homK W _ hβ μ α) Γ) ∧
    ∀ Γ : ∀ j, DensityMatrix d (Ls j),
      (∀ j, IsGrandCanonical (homK W (Ls j) β μ α) (isSelfAdjoint_homK W _ hβ μ α) (Γ j)) →
      LimitsBlowUp (fun j => (Γ j).momentumMeasure) ∧
        CutBlowUp (fun j => (Γ j).momentumMeasure) := by
  obtain ⟨B, -, hB⟩ := hS
  have hq (L : ℝ) [Fact (0 < L)] (n : ℕ) (ψ : sector d L n) :
      0 ≤ (fun _ _ => 0 : ∀ n, sector d L n → ℝ) n ψ := le_rfl
  refine ⟨fun j => ?_, fun Γ hΓ => ?_⟩
  · obtain ⟨Γ, h⟩ := exists_localGibbs_of_coercive hd hβ W (I.constM (Ls j) β μ α) (half_pos hβ)
      (hq (Ls j)) (coercive_constM W (hR j) hB hβ μ α)
    exact ⟨Γ, (isGrandCanonical_homK_iff W hβ μ α Γ).2 h⟩
  · obtain ⟨c, hc, C', L₀, h⟩ := localGibbs_bounds hd W hβ (max |β * μ| (max ‖β • α‖ |β|)) (half_pos hβ)
      (β * (|B| + |μ| + ‖α‖ ^ 2))
    refine blowUp_of_stationary Ls hd W hW hL Γ (fun j t => evolve_homK_grand hβ W μ α (hΓ j) t) hc
      (C := C') ?_
    filter_upwards [hL.eventually_ge_atTop L₀] with j hj
    obtain ⟨h1, h2, h3, -⟩ := h (Ls j) hj (I.constM (Ls j) β μ α) (bddBy_constM _ β μ α) _ (hq (Ls j))
      (coercive_constM W (hR j) hB hβ μ α) (Γ j) ((isGrandCanonical_homK_iff W hβ μ α _).1 (hΓ j))
    exact ⟨h1, h2, h3⟩

/-- Canonical states. -/
theorem gibbs_canonical (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hd : 1 ≤ d) (W : Interaction d R)
    (hW : W.toFun ≠ 0) (hS : W.Stable) (hL : Tendsto Ls atTop atTop) (hR : ∀ j, 2 * R < Ls j)
    {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) (N : ℕ → ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hN : Tendsto (fun j => (N j : ℝ) / Ls j ^ d) atTop (𝓝 ρ)) :
    (∀ j, ∃ Γ, IsCanonical (homK W (Ls j) β μ α) (isSelfAdjoint_homK W _ hβ μ α) (N j) Γ) ∧
    ∀ Γ : ∀ j, DensityMatrix d (Ls j),
      (∀ j, IsCanonical (homK W (Ls j) β μ α) (isSelfAdjoint_homK W _ hβ μ α) (N j) (Γ j)) →
      LimitsBlowUp (fun j => (Γ j).momentumMeasure) ∧
        CutBlowUp (fun j => (Γ j).momentumMeasure) := by
  obtain ⟨B, -, hB⟩ := hS
  refine ⟨fun j => ?_, fun Γ hΓ => ?_⟩
  · obtain ⟨Γ, h⟩ := exists_isCanonical hd hβ W (I.constM (Ls j) β μ α) (N j)
    exact ⟨Γ, (isCanonical_homK_iff W hβ μ α (N j) Γ).2 h⟩
  · obtain ⟨C', L₀, h⟩ := canonical_bounds hd W hβ (max |β * μ| (max ‖β • α‖ |β|)) (half_pos hβ)
      (β * (|B| + |μ| + ‖α‖ ^ 2)) (2 * ρ)
    refine blowUp_of_stationary Ls hd W hW hL Γ (fun j t => evolve_homK_canonical hβ W μ α (hΓ j) t)
      (half_pos hρ) (C := max C' (2 * ρ)) ?_
    filter_upwards [hL.eventually_ge_atTop L₀, hN.eventually (eventually_ge_nhds (half_lt_self hρ)),
      hN.eventually (eventually_le_nhds (show ρ < 2 * ρ by linarith))] with j hj h1 h2
    have hV : 0 < Ls j ^ d := pow_pos Fact.out d
    obtain ⟨h3, h4⟩ := h (Ls j) hj (I.constM (Ls j) β μ α) (bddBy_constM _ β μ α)
      (coercive_constM W (hR j) hB hβ μ α) (N j) ((div_le_iff₀ hV).1 h2) (Γ j)
      ((isCanonical_homK_iff W hβ μ α (N j) _).1 (hΓ j))
    rw [h3]
    exact ⟨ENNReal.ofReal_le_ofReal h1, ENNReal.ofReal_le_ofReal (h2.trans (le_max_right _ _)),
      h4.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩

end NYMomentum.L

end
