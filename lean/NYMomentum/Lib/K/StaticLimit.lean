module

public import NYMomentum.Defs.IsLocalGibbs
public import NYMomentum.Lib.E.EtaLimit
public import NYMomentum.Lib.F.WeakLimit
public import NYMomentum.Lib.K.StaticBound

/-!
# The static equation of the limit states

(2351-2378): every limit of the averaged word functionals of local Gibbs states satisfies the static
equation of `r_static`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

public section

namespace NYMomentum.K

open B E Shared

variable {d : ℕ} {βs R : ℝ}

/-- **The static equation of the limit states** (2351-2378). -/
theorem staticEquation_of_tendsto (W : Interaction d R) (hR : 0 ≤ R) (hβ : 0 < βs)
    (m : Multipliers d 1 βs) (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hL : Tendsto Ls atTop atTop)
    (Γ : ∀ j, DensityMatrix d (Ls j))
    (hG : ∀ᶠ j in atTop, IsLocalGibbs hβ W (m.scale (Ls j)) (Γ j)) {C₀ : ℝ}
    (hb : ∀ᶠ j in atTop, (Γ j).density ≤ ENNReal.ofReal C₀ ∧
      (Γ j).kineticDensity ≤ ENNReal.ofReal C₀)
    (h : TightDense fun j => (Γ j).momentumMeasure) (φ : Mollifier d) (s : ℕ → ℕ)
    (θ : Word d → ℂ) (hs : StrictMono s)
    (hθ : ∀ w, Tendsto (fun j => (Γ (s j)).avgWord w) atTop (𝓝 (θ w))) :
    StaticEquation θ W φ := by
  intro f₁ f₂ g₁ g₂
  obtain ⟨r, hr, ν, hν, hw⟩ := F.exists_weak_limit (F.tightDense_comp h hs)
  have hsr : StrictMono fun j => s (r j) := hs.comp hr
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨C₁, hC₁, H⟩ := exists_static_bound W hR hβ m φ f₁ f₂ g₁ g₂
  have hθ' : ∀ w, Tendsto (fun j => (Γ (s (r j))).avgWord w) atTop (𝓝 (θ w)) := fun w =>
    (hθ w).comp hr.tendsto_atTop
  have key : ∀ (η : {η : ℝ // 0 < η}) (δ : ℝ), 0 < δ →
      ‖weakL θ W φ η f₁ f₂ g₁ g₂ - 0‖ ≤ (C₁ + 1) * (δ + ∫ p, eD φ η δ p ∂ν) := by
    intro η δ hδ
    set C₂ := max C₀ 0 with hC₂
    have hC20 : 0 ≤ C₂ := le_max_right _ _
    have hest : ∀ᶠ j in atTop, ‖weakL (Γ (s (r j))).avgWord W φ η f₁ f₂ g₁ g₂ -
        Complex.I * ((2 * (0 : ℝ) : ℝ) : ℂ) *
          (pairFn (Γ (s (r j))).avgWord f₁.toCc f₂.toCc g₁.toCc g₂.toCc -
            pairFn (Γ (s (r j))).avgWord f₁.toCc f₂.toCc g₁.toCc g₂.toCc)‖ₑ ≤
        ENNReal.ofReal (C₁ + 1) * (ENNReal.ofReal δ +
          ∫⁻ p, ENNReal.ofReal (eD φ η δ p) ∂(Γ (s (r j))).momentumMeasure) := by
      have hLs : Tendsto (fun j => Ls (s (r j))) atTop atTop := hL.comp hsr.tendsto_atTop
      have e1 := hLs.eventually (H η (δ / (1 + 3 * C₂)) (by positivity))
      filter_upwards [e1, hsr.tendsto_atTop.eventually hG, hsr.tendsto_atTop.eventually hb]
        with j h1 h2 h3
      obtain ⟨G⟩ := NYMomentum.L.exists_eigenState hβ W _ h2
      have h4 := h1 inferInstance (Γ (s (r j))) G δ hδ
      rw [mul_zero, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
      refine h4.trans ?_
      have h5 : ENNReal.ofReal (δ / (1 + 3 * C₂)) *
          (1 + (Γ (s (r j))).density + 2 * (Γ (s (r j))).kineticDensity) ≤ ENNReal.ofReal δ := by
        have h6 : (1 : ℝ≥0∞) + (Γ (s (r j))).density + 2 * (Γ (s (r j))).kineticDensity ≤
            ENNReal.ofReal (1 + 3 * C₂) := by
          have k0 : ENNReal.ofReal C₀ ≤ ENNReal.ofReal C₂ :=
            ENNReal.ofReal_le_ofReal (le_max_left _ _)
          have k1 : ENNReal.ofReal (1 + 3 * C₂) =
              1 + ENNReal.ofReal C₂ + 2 * ENNReal.ofReal C₂ := by
            have k2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
            rw [k2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add zero_le_one hC20,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
          rw [k1]
          gcongr
          · exact h3.1.trans k0
          · exact h3.2.trans k0
        refine (mul_le_mul_right h6 _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
      set I := ∫⁻ p, ENNReal.ofReal (eD φ η δ p) ∂(Γ (s (r j))).momentumMeasure
      calc _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal δ + I) + (ENNReal.ofReal δ + I) :=
            add_le_add le_rfl (h5.trans le_self_add)
        _ = _ := by rw [ENNReal.ofReal_add hC₁ zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    have := weakL_bound (Ls := fun j => Ls (s (r j))) (Γ := fun j => Γ (s (r j)))
      (Γp := fun j => Γ (s (r j))) (Γm := fun j => Γ (s (r j))) hθ' hθ' hθ' U hU (μ := ν)
      (hsr.tendsto_atTop.eventually (F.eventually_isFiniteMeasure h)) (fun f => (hw f).mono_left hU)
      (x := fun _ => 0) (ℓ := 0) tendsto_const_nhds f₁ f₂ g₁ g₂ (by positivity) hδ hest
    simpa using this
  exact tendsto_weakL (by positivity : 0 ≤ C₁ + 1) key

end NYMomentum.K

end
