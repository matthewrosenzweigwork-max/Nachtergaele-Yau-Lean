module

public import NYMomentum.Lib.F.PairVanish
public import NYMomentum.Lib.F.Riesz

/-!
# Vanishing of the two-particle density matrix

From `B = 0` to `𝒢 = 0` (tex 1830-1863). If `g₁, g₂` are far apart then `⟨a(g₂)a(g₁)Ω, a(W_z f₂) a_z Ω⟩ = 0` for all `z` and all `f₂`; where
`W(x - z) ≠ 0` one can divide by `W(x - z)`. This pointwise argument in `z` replaces the polynomial approximation of the paper.
A second application of cor:unique removes the restrictions on the supports.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff

public section

namespace NYMomentum.F

open Shared

variable {d : ℕ} {R : ℝ}

namespace MState

variable {κ : Measure (Space d)} [IsFiniteMeasure κ] (S : MState κ)

/-- The step from `B = 0` to `𝒢 = 0` for restricted supports (1830-1859). -/
theorem Q_eq_zero_of_pairL (W : Interaction d R)
    (hB : ∀ f₁ f₂ g₁ g₂ : CcSmooth d, S.pairL W f₁.toCc f₂.toCc g₁.toCc g₂.toCc -
      conj (S.pairL W g₁.toCc g₂.toCc f₁.toCc f₂.toCc) = 0)
    {f₁ f₂ g₁ g₂ : CcSmooth d} (hg : ∀ z x, g₁.1 z ≠ 0 → g₂.1 x ≠ 0 → R < ‖x - z‖)
    (hf : ∀ z x, f₁.1 z ≠ 0 → f₂.1 x ≠ 0 → W.toFun (x - z) ≠ 0) :
    S.Q ![f₁.toCc, f₂.toCc, g₁.toCc, g₂.toCc] S.Ω = 0 := by
  set Ψ := S.an (fs g₂.toCc) (S.an (fs g₁.toCc) S.Ω) with hΨ
  have h1 : ∀ a b : CcSmooth d, S.pairL W a.toCc b.toCc g₁.toCc g₂.toCc = 0 := fun a b => by
    have h := hB a b g₁ g₂
    rwa [S.pairL_eq_zero W a.toCc b.toCc hg, map_zero, sub_zero] at h
  have h2 : ∀ (b : CcSmooth d) (z : Space d), ⟪Ψ, S.an (fs (W.mulAt z b.toCc)) (S.vec z)⟫_ℂ = 0 := by
    intro b
    have hc : Continuous fun z => ⟪Ψ, S.an (fs (W.mulAt z b.toCc)) (S.vec z)⟫_ℂ :=
      continuous_const.inner ((S.an.continuous.comp (continuous_fs_of (continuous_ccLp_mulAt W b.toCc))).clm_apply S.continuous_vec)
    have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) hc.locallyIntegrable fun g h3 h4 => by
      rw [← h1 (ofRealCc g h3 h4) b, pairL]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [ofRealCc, CcSmooth.toCc, Complex.conj_ofReal, Complex.real_smul]
      rfl
    have h5 := (hc.ae_eq_iff_eq volume (continuous_const (y := (0 : ℂ)))).1 hae
    exact fun z => congrFun h5 z
  have h3 : ∀ z, (∀ x, f₂.1 x ≠ 0 → W.toFun (x - z) ≠ 0) → ⟪Ψ, S.an (fs f₂.toCc) (S.vec z)⟫_ℂ = 0 := by
    intro z hz
    let L : Sym d →L[ℂ] ℂ := (innerSL ℂ Ψ).comp ((ContinuousLinearMap.apply ℂ S.H (S.vec z)).comp S.an)
    obtain ⟨χ, -, hχ⟩ := exists_riesz L
    obtain ⟨B, hB0, hB⟩ := interaction_bdd W
    have hm : MemLp (fun x => (W.toFun (x - z) : ℂ) * χ x) 2 (volume : Measure (Space d)) := by
      refine (Lp.memLp χ).of_le_mul (c := B) ?_ (Eventually.of_forall fun x => ?_)
      · exact ((Complex.continuous_ofReal.comp (W.continuous'.comp (continuous_id.sub continuous_const))).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable χ)
      · rw [norm_mul, Complex.norm_real]; gcongr; exact hB _
    have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero (hm.locallyIntegrable (by norm_num)) fun g h4 h5 => by
      have h6 : L (fs (W.mulAt z (ofRealCc g h4 h5).toCc)) = 0 := h2 (ofRealCc g h4 h5) z
      rw [hχ] at h6
      rw [← h6]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Interaction.mulAt, ofRealCc, CcSmooth.toCc, map_mul, Complex.conj_ofReal, Complex.real_smul]
      ring
    have h7 : L (fs f₂.toCc) = 0 := by
      rw [hχ]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      by_cases hx' : f₂.1 x = 0
      · simp [CcSmooth.toCc, hx']
      · have h8 : χ x = 0 := (mul_eq_zero.1 hx).resolve_left (Complex.ofReal_ne_zero.2 (hz x hx'))
        rw [h8, mul_zero]; rfl
    exact h7
  have h4 := S.integral_conj_inner_vec f₁.toCc ((S.an (fs f₂.toCc)).adjoint Ψ)
  rw [ContinuousLinearMap.adjoint_inner_left] at h4
  change ⟪Ψ, S.an (fs f₂.toCc) (S.an (fs f₁.toCc) S.Ω)⟫_ℂ = 0
  rw [← h4]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : f₁.1 z = 0
  · simp [CcSmooth.toCc, hz]
  · simp only [ContinuousLinearMap.adjoint_inner_left, Pi.zero_apply]
    rw [h3 z fun x hx => hf z x hz hx, mul_zero]

/-- The second application of cor:unique (1861-1866): `f₁, f₂` with small support, `g₁, g₂` arbitrary. -/
theorem Q_eq_zero_local (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0)
    (hB : ∀ f₁ f₂ g₁ g₂ : CcSmooth d, S.pairL W f₁.toCc f₂.toCc g₁.toCc g₂.toCc -
      conj (S.pairL W g₁.toCc g₂.toCc f₁.toCc f₂.toCc) = 0)
    {N : ℕ → ℝ} (hN : ∀ i, 0 ≤ N i) (hN' : Tendsto N atTop atTop) {C c : ℝ} (hc : 0 < c)
    (e : ∀ i, err κ (N i) ≤ C * Real.exp (-c * N i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (c₁ c₂ : Space d) (f₁ f₂ g₁ g₂ : CcSmooth d), (∀ x, f₁.1 x ≠ 0 → ‖x - c₁‖ ≤ r) →
      (∀ x, f₂.1 x ≠ 0 → ‖x - c₂‖ ≤ r) → S.Q ![f₁.toCc, f₂.toCc, g₁.toCc, g₂.toCc] S.Ω = 0 := by
  obtain ⟨w₀, hw₀⟩ : ∃ w, W.toFun w ≠ 0 := Function.ne_iff.1 hW
  obtain ⟨s, hs, hsW⟩ := Metric.eventually_nhds_iff.1 (W.continuous'.continuousAt.eventually_ne hw₀)
  refine ⟨s / 8, by positivity, fun c₁ c₂ f₁ f₂ g₁ g₂ h₁ h₂ => ?_⟩
  obtain ⟨ρ₃, h₃, H₃⟩ := exists_support_ball g₁.toCc
  obtain ⟨ρ₄, h₄, H₄⟩ := exists_support_ball g₂.toCc
  obtain ⟨b, hb⟩ := exists_far hd (2 * (ρ₃ + ρ₄) + 2 + |R|)
  have h0 := (S.eapprox_pair hN hc e ![f₁.toCc, f₂.toCc, g₁.toCc, g₂.toCc]).eq_zero hN'
    (joinR ![-c₁, w₀ - c₂, 0, b]) (r := min 1 (s / 8)) (by positivity) fun U hU => ?_
  · have h6 := congrFun h0 (joinR fun _ => 0)
    simp only [prR_joinR, tr_zero, Pi.zero_apply] at h6
    exact h6
  · have hU' : ∀ k, ‖prR k U - (![-c₁, w₀ - c₂, 0, b] : Fin 4 → Space d) k‖ < min 1 (s / 8) := fun k => by
      have h5 := norm_prR_sub_le k U (joinR ![-c₁, w₀ - c₂, 0, b])
      rw [prR_joinR] at h5
      rw [mem_ball, dist_eq_norm] at hU
      exact h5.trans_lt hU
    have hU1 : ∀ k, ‖prR k U - (![-c₁, w₀ - c₂, 0, b] : Fin 4 → Space d) k‖ ≤ 1 := fun k => (hU' k).le.trans (min_le_left _ _)
    have hU2 : ∀ k, ‖prR k U - (![-c₁, w₀ - c₂, 0, b] : Fin 4 → Space d) k‖ ≤ s / 8 := fun k => (hU' k).le.trans (min_le_right _ _)
    have hb' : 2 * (ρ₃ + ρ₄) + 2 + |R| < ‖b - 0‖ := by rwa [sub_zero]
    rw [← tr_vec4]
    refine S.Q_eq_zero_of_pairL W hB (f₁ := trS (prR 0 U) f₁) (f₂ := trS (prR 1 U) f₂) (g₁ := trS (prR 2 U) g₁)
      (g₂ := trS (prR 3 U) g₂) (fun z x hz hx => ?_) fun z x hz hx => ?_
    · exact far_of ((H₃ _ hz).trans (by linarith)) ((H₄ _ hx).trans (by linarith)) (hU1 2) (hU1 3) hb'
    · refine hsW ?_
      rw [dist_eq_norm]
      have e1 := h₁ _ hz
      have e2 := h₂ _ hx
      have e3 : ‖prR 0 U - -c₁‖ ≤ s / 8 := hU2 0
      have e4 : ‖prR 1 U - (w₀ - c₂)‖ ≤ s / 8 := hU2 1
      have e5 : x - z - w₀ = (x - prR 1 U - c₂) + (prR 1 U - (w₀ - c₂)) - ((z - prR 0 U - c₁) + (prR 0 U - -c₁)) := by abel
      rw [e5]
      calc _ ≤ (s / 8 + s / 8) + (s / 8 + s / 8) :=
            (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add e2 e4))
              ((norm_add_le _ _).trans (add_le_add e1 e3)))
        _ < s := by linarith

/-- **The two-particle density matrix vanishes** (1861-1866), in the form `a(v) a(u) Ω = 0` for all symbols. -/
theorem an_an_eq_zero (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0)
    (hB : ∀ f₁ f₂ g₁ g₂ : CcSmooth d, S.pairL W f₁.toCc f₂.toCc g₁.toCc g₂.toCc -
      conj (S.pairL W g₁.toCc g₂.toCc f₁.toCc f₂.toCc) = 0)
    {N : ℕ → ℝ} (hN : ∀ i, 0 ≤ N i) (hN' : Tendsto N atTop atTop) {C c : ℝ} (hc : 0 < c)
    (e : ∀ i, err κ (N i) ≤ C * Real.exp (-c * N i)) (u v : Sym d) : S.an v (S.an u S.Ω) = 0 := by
  obtain ⟨r, hr, h⟩ := S.Q_eq_zero_local hd W hW hB hN hN' hc e
  -- `u ↦ ⟨Y, a(v) a(u) Ω⟩` and `v ↦ ⟨Y, a(v) ψ⟩` as functionals
  let L₁ : S.H → Sym d → Sym d →L[ℂ] ℂ := fun Y v =>
    (innerSL ℂ Y).comp ((S.an v).comp ((ContinuousLinearMap.apply ℂ S.H S.Ω).comp S.an))
  let L₂ : S.H → S.H → Sym d →L[ℂ] ℂ := fun Y ψ => (innerSL ℂ Y).comp ((ContinuousLinearMap.apply ℂ S.H ψ).comp S.an)
  -- arbitrary `f₁, f₂`
  have h1 : ∀ (g₁ g₂ : CcSmooth d) (u v : Sym d), ⟪S.an (fs g₂.toCc) (S.an (fs g₁.toCc) S.Ω), S.an v (S.an u S.Ω)⟫_ℂ = 0 := by
    intro g₁ g₂ u v
    refine clm_eq_zero_of_local (L₂ (S.an (fs g₂.toCc) (S.an (fs g₁.toCc) S.Ω)) (S.an u S.Ω)) hr (fun c₂ f₂ h₂ => ?_) v
    exact clm_eq_zero_of_local (L₁ (S.an (fs g₂.toCc) (S.an (fs g₁.toCc) S.Ω)) (fs f₂.toCc)) hr
      (fun c₁ f₁ h₁ => h c₁ c₂ f₁ f₂ g₁ g₂ h₁ h₂) u
  -- arbitrary `g₁, g₂`
  have h2 : ∀ u' v' : Sym d, ⟪S.an v (S.an u S.Ω), S.an v' (S.an u' S.Ω)⟫_ℂ = 0 := by
    intro u' v'
    refine clm_eq_zero_of_local (L₂ (S.an v (S.an u S.Ω)) (S.an u' S.Ω)) hr (fun c₂ g₂ _ => ?_) v'
    refine clm_eq_zero_of_local (L₁ (S.an v (S.an u S.Ω)) (fs g₂.toCc)) hr (fun c₁ g₁ _ => ?_) u'
    change ⟪S.an v (S.an u S.Ω), S.an (fs g₂.toCc) (S.an (fs g₁.toCc) S.Ω)⟫_ℂ = 0
    rw [← inner_conj_symm, h1 g₁ g₂ u v, map_zero]
  exact inner_self_eq_zero.1 (h2 u v)

end MState

end NYMomentum.F

end
