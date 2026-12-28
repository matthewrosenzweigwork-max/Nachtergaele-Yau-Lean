module

public import NYMomentum.Defs.IteratedBlowUp
public import NYMomentum.Defs.MultipliersVariation
public import NYMomentum.Lib.F.Large
public import NYMomentum.Lib.F.Moments
public import NYMomentum.Lib.K.StaticLimit
public import NYMomentum.Lib.K.Uniform
public import NYMomentum.Lib.L.Average

/-!
# The conclusions for the local Gibbs states

(2453-2479): blow-up of the momentum distributions of the initial states and of the time averages, and
failure of exponential moment bounds which are uniform on the hydrodynamic time scale.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.K

variable {d : ℕ} {R : ℝ}

/-- An interaction with a decomposition does not vanish. -/
theorem ne_zero_of_decomposition {W : Interaction d R} (D : Decomposition W) : W.toFun ≠ 0 := by
  intro h
  have h1 := D.sum_eq 0
  rw [h, Pi.zero_apply] at h1
  linarith [D.pos_zero, posDef_zero_nonneg D]

/-- The evolution at time zero does not change the momentum measure. -/
theorem momentumMeasure_evolve_zero {L : ℝ} [Fact (0 < L)] (W : Interaction d R)
    (Γ : DensityMatrix d L) : (Γ.evolve W 0).momentumMeasure = Γ.momentumMeasure := by
  have h0 : (Γ.evolve W 0).op = Γ.op := by
    rw [E.evolve_op, neg_zero, A.propagator_zero, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]
  rw [DensityMatrix.momentumMeasure, DensityMatrix.momentumMeasure]
  simp only [DensityMatrix.N, h0]

/-- Blow-up of the initial states (2351-2378). -/
theorem limitsBlowUp_localGibbs (hd : 1 ≤ d) (W : Interaction d R) (hR : 0 ≤ R)
    (hW : W.toFun ≠ 0) {βs : ℝ} (hβ : 0 < βs) (m : Multipliers d 1 βs) (Ls : ℕ → ℝ)
    [∀ j, Fact (0 < Ls j)] (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j))
    (hG : ∀ᶠ j in atTop, IsLocalGibbs hβ W (m.scale (Ls j)) (Γ j)) {C₀ : ℝ}
    (hb : ∀ᶠ j in atTop, (Γ j).density ≤ ENNReal.ofReal C₀ ∧
      (Γ j).kineticDensity ≤ ENNReal.ofReal C₀)
    (h : TightDense fun j => (Γ j).momentumMeasure) :
    LimitsBlowUp fun j => (Γ j).momentumMeasure := by
  obtain ⟨φ⟩ := F.nonempty_mollifier d
  exact F.limitsBlowUp_of_limitData hd W hW φ fun s ν _ hs hw =>
    E.nonempty_limitData_static hd W Ls hL Γ h φ
      (fun s θ hs hθ => staticEquation_of_tendsto W hR hβ m Ls hL Γ hG hb h φ s θ hs hθ) s hs ν hw

/-- No Gaussian moment bound is uniform on the hydrodynamic time scale (2465-2479). -/
theorem not_uniform_gaussian (W : Interaction d R) (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]
    (Γ : ∀ j, DensityMatrix d (Ls j)) (h : IteratedBlowUp fun j => (Γ j).momentumMeasure) :
    ∀ T₀ > 0, ¬ ∃ c > 0, ∃ C : ℝ, ∀ K > 0,
      limsup (fun j => ⨆ t ∈ Set.Icc 0 (T₀ * Ls j), ∫⁻ p in {p | ‖p‖ ≤ K},
        ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂((Γ j).evolve W t).momentumMeasure) atTop
          ≤ ENNReal.ofReal C := by
  rintro T₀ hT ⟨c, hc, C₁, hC⟩
  have h1 := h c hc (fun r => Real.exp (c * r ^ 2)) (Or.inr rfl)
  have h2 : ∀ᶠ K : ℝ in atTop, ENNReal.ofReal C₁ < liminf (fun j => ∫⁻ p in {p | ‖p‖ ≤ K},
      ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂(Γ j).momentumMeasure) atTop :=
    h1.eventually_const_lt ENNReal.ofReal_lt_top
  obtain ⟨K₁, h3, h4⟩ := (h2.and (eventually_gt_atTop 0)).exists
  refine absurd (hC K₁ h4) (not_le.2 (h3.trans_le ?_))
  refine (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans ?_
  refine limsup_le_limsup (Eventually.of_forall fun j => ?_) (by isBoundedDefault)
    (by isBoundedDefault)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (T₀ * Ls j) :=
    ⟨le_rfl, mul_nonneg (le_of_lt hT) (le_of_lt (Fact.out : 0 < Ls j))⟩
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (t : ℝ) (_ : t ∈ Set.Icc 0 (T₀ * Ls j)) =>
    ∫⁻ p in {p | ‖p‖ ≤ K₁}, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2))
      ∂((Γ j).evolve W t).momentumMeasure) 0 h0)
  rw [momentumMeasure_evolve_zero]

end NYMomentum.K

end
