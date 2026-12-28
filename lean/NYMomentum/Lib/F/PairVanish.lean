module

public import NYMomentum.Lib.F.Terms

/-!
# Vanishing of the contribution of `W(x₁ - x₂)`

By the two-particle equation, `B = -K - J - iℓ𝒢_σ` is exponentially approximated as a function of the four translations. It vanishes when the
supports of `f₁, f₂` and those of `g₁, g₂` are far apart, hence identically by cor:unique (tex 1815-1829).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise

public section

namespace NYMomentum.F

open Shared

variable {d : ℕ} {R : ℝ}

theorem tr_vec4 (U : EuclideanSpace ℝ (Fin (4 * d))) (a b c e : Cc d) :
    ![tr (prR 0 U) a, tr (prR 1 U) b, tr (prR 2 U) c, tr (prR 3 U) e] = fun k => tr (prR k U) (![a, b, c, e] k) := by
  funext k; fin_cases k <;> rfl

theorem exists_support_ball (f : Cc d) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ x, f.1 x ≠ 0 → ‖x‖ ≤ ρ := by
  obtain ⟨ρ, hρ⟩ := f.2.2.isCompact.isBounded.exists_norm_le
  exact ⟨|ρ|, abs_nonneg ρ, fun x hx => (hρ x (subset_tsupport _ hx)).trans (le_abs_self ρ)⟩

/-- points in translated supports are far apart -/
theorem far_of {ρ : ℝ} {z x p q a b : Space d} (hz : ‖z - p‖ ≤ ρ) (hx : ‖x - q‖ ≤ ρ) (hp : ‖p - a‖ ≤ 1) (hq : ‖q - b‖ ≤ 1)
    (h : 2 * ρ + 2 + |R| < ‖b - a‖) : R < ‖x - z‖ := by
  have e : b - a = (x - z) + ((z - p) + (p - a)) - ((x - q) + (q - b)) := by abel
  have h1 : ‖b - a‖ ≤ ‖x - z‖ + (‖z - p‖ + ‖p - a‖) + (‖x - q‖ + ‖q - b‖) := by
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))) (norm_add_le _ _))
  linarith [le_abs_self R]

theorem exists_far (hd : 1 ≤ d) (M : ℝ) : ∃ c : Space d, M < ‖c‖ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact NormedSpace.exists_lt_norm ℝ (Space d) M

namespace MState

variable {κ : Measure (Space d)} [IsFiniteMeasure κ] (S : MState κ)

theorem pairL_eq_zero (W : Interaction d R) {f₁ f₂ : Cc d} (g₁ g₂ : Cc d)
    (h : ∀ z x, f₁.1 z ≠ 0 → f₂.1 x ≠ 0 → R < ‖x - z‖) : S.pairL W f₁ f₂ g₁ g₂ = 0 := by
  rw [pairL]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : f₁.1 z = 0
  · simp [hz]
  · have h1 : fs (W.mulAt z f₂) = 0 := fs_eq_zero fun x => by
      change (W.toFun (x - z) : ℂ) * f₂.1 x = 0
      by_cases hx : f₂.1 x = 0
      · rw [hx, mul_zero]
      · rw [interaction_eq_zero W (h z x hz hx), Complex.ofReal_zero, zero_mul]
    simp [h1]

variable {S} in
/-- The two-particle equation with `a_z Ω` instead of the mollified fields (1514-1524, 1705-1712). -/
theorem Rep.weak_limit {θ : Word d → ℂ} (h : S.Rep θ) (W : Interaction d R) (φ : Mollifier d) {a : ℂ} {f₁ f₂ g₁ g₂ : CcSmooth d}
    (hw : Tendsto (fun η : {η : ℝ // 0 < η} => kinTerm θ f₁ f₂ g₁ g₂
      + (pairTerm θ W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc - conj (pairTerm θ W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc))
      + (thirdTerm θ W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc - conj (thirdTerm θ W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc)))
      lη (𝓝 a)) :
    S.pairL W f₁.toCc f₂.toCc g₁.toCc g₂.toCc - conj (S.pairL W g₁.toCc g₂.toCc f₁.toCc f₂.toCc) =
      a + -1 * kinTerm θ f₁ f₂ g₁ g₂ + (-1 * S.thirdL W 0 ![f₁.toCc, f₂.toCc, g₁.toCc, g₂.toCc] +
        -1 * S.thirdL W 1 ![f₁.toCc, f₂.toCc, g₁.toCc, g₂.toCc] + S.thirdL W 2 ![f₁.toCc, f₂.toCc, g₁.toCc, g₂.toCc] +
        S.thirdL W 3 ![f₁.toCc, f₂.toCc, g₁.toCc, g₂.toCc]) := by
  have hcc := fun (x : ℂ) => (Complex.continuous_conj.tendsto x)
  have h1 := (h.tendsto_pairTerm W φ f₁.toCc f₂.toCc g₁.toCc g₂.toCc).sub
    ((hcc _).comp (h.tendsto_pairTerm W φ g₁.toCc g₂.toCc f₁.toCc f₂.toCc))
  have h2 := (h.tendsto_thirdTerm W φ f₁.toCc f₂.toCc g₁.toCc g₂.toCc).sub
    ((hcc _).comp (h.tendsto_thirdTerm W φ g₁.toCc g₂.toCc f₁.toCc f₂.toCc))
  have h3 := tendsto_nhds_unique hw ((h1.const_add (kinTerm θ f₁ f₂ g₁ g₂)).add h2)
  rw [h3, S.conj_thirdL]
  ring

/-- the terms of `J` as functions of the translations -/
theorem eapprox_thirdL {N : ℕ → ℝ} (hN : ∀ i, 0 ≤ N i) {C c : ℝ} (hc : 0 < c) (herr : ∀ i, err κ (N i) ≤ C * Real.exp (-c * N i))
    (W : Interaction d R) (k : Fin 4) (f : Fin 4 → Cc d) :
    EApprox N fun U => S.thirdL W k fun l => tr (prR l U) (f l) := by
  obtain ⟨C', hC', h2, h1⟩ := exists_bound_update W k f
  set K := tsupport (f k).1 + closedBall (0 : Space d) R with hK
  have hKc : IsCompact K := isCompact_nbhd (R := R) (f k)
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  refine (S.eapprox_third hN hc herr (h := fun l y => Function.update f k (W.mulAt y (f k)) l)
    (continuous_ccLp_update W k f) hC' (fun l y => h2 y l) (fun l y => h1 y l) (volume.restrict K) k).congr fun U => ?_
  have e : ∀ y, Function.update (fun l => tr (prR l U) (f l)) k (W.mulAt (prR k U + y) (tr (prR k U) (f k))) =
      fun l => tr (prR l U) (Function.update f k (W.mulAt y (f k)) l) := by
    intro y
    funext l
    by_cases hl : l = k
    · subst hl; simp only [Function.update_self, mulAt_tr]
    · simp only [Function.update_of_ne hl]
  rw [thirdL, ← integral_add_left_eq_self _ (prR k U), setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [e]
  · intro y hy
    refine S.Q_eq_zero (k := k) ?_ _
    simp only [Function.update_self]
    exact fs_eq_zero fun x => mulAt_eq_zero W (f k) hy (x - prR k U)

variable {S} in
/-- the kinetic term as a function of the translations -/
theorem Rep.eapprox_kin {θ : Word d → ℂ} (h : S.Rep θ) {N : ℕ → ℝ} (hN : ∀ i, 0 ≤ N i) {C c : ℝ} (hc : 0 < c)
    (herr : ∀ i, err κ (N i) ≤ C * Real.exp (-c * N i)) (f₁ f₂ g₁ g₂ : CcSmooth d) :
    EApprox N fun U => kinTerm θ (trS (prR 0 U) f₁) (trS (prR 1 U) f₂) (trS (prR 2 U) g₁) (trS (prR 3 U) g₂) := by
  have hQ := fun f => S.eapprox_pair hN hc herr f
  refine ((((((hQ ![f₁.lap, f₂.toCc, g₁.toCc, g₂.toCc]).const_mul hN (-1)).add hN
    ((hQ ![f₁.toCc, f₂.lap, g₁.toCc, g₂.toCc]).const_mul hN (-1))).add hN
    (hQ ![f₁.toCc, f₂.toCc, g₁.lap, g₂.toCc])).add hN (hQ ![f₁.toCc, f₂.toCc, g₁.toCc, g₂.lap])).const_mul hN (1 / 2)).congr
    fun U => ?_
  simp only [kinTerm, lap_trS, toCc_trS, h.pairFn_eq, tr_vec4]
  ring

/-- **`B` vanishes** (1815-1829). -/
theorem pairL_eq_conj (hd : 1 ≤ d) (W : Interaction d R) (φ : Mollifier d) {κp κm : Measure (Space d)} [IsFiniteMeasure κp]
    [IsFiniteMeasure κm] {Sp : MState κp} {Sm : MState κm} {θ θp θm : Word d → ℂ} (h : S.Rep θ) (hp : Sp.Rep θp) (hm : Sm.Rep θm)
    {N : ℕ → ℝ} (hN : ∀ i, 0 ≤ N i) (hN' : Tendsto N atTop atTop) {C c : ℝ} (hc : 0 < c)
    (e : ∀ i, err κ (N i) ≤ C * Real.exp (-c * N i)) (ep : ∀ i, err κp (N i) ≤ C * Real.exp (-c * N i))
    (em : ∀ i, err κm (N i) ≤ C * Real.exp (-c * N i)) (ℓ cp cm : ℝ)
    (hw : ∀ f₁ f₂ g₁ g₂ : CcSmooth d, Tendsto (fun η : {η : ℝ // 0 < η} => kinTerm θ f₁ f₂ g₁ g₂
      + (pairTerm θ W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc - conj (pairTerm θ W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc))
      + (thirdTerm θ W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc - conj (thirdTerm θ W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc)))
      lη (𝓝 (-(Complex.I * ℓ) * (cp * pairFn θp f₁.toCc f₂.toCc g₁.toCc g₂.toCc
        - cm * pairFn θm f₁.toCc f₂.toCc g₁.toCc g₂.toCc))))
    (f₁ f₂ g₁ g₂ : CcSmooth d) :
    S.pairL W f₁.toCc f₂.toCc g₁.toCc g₂.toCc - conj (S.pairL W g₁.toCc g₂.toCc f₁.toCc f₂.toCc) = 0 := by
  set F : EuclideanSpace ℝ (Fin (4 * d)) → ℂ := fun U =>
    S.pairL W (trS (prR 0 U) f₁).toCc (trS (prR 1 U) f₂).toCc (trS (prR 2 U) g₁).toCc (trS (prR 3 U) g₂).toCc -
      conj (S.pairL W (trS (prR 2 U) g₁).toCc (trS (prR 3 U) g₂).toCc (trS (prR 0 U) f₁).toCc (trS (prR 1 U) f₂).toCc) with hF
  -- exponential approximation, from the equation
  have hT := fun k => S.eapprox_thirdL hN hc e W k ![f₁.toCc, f₂.toCc, g₁.toCc, g₂.toCc]
  have happ : EApprox N F := by
    refine (((((Sp.eapprox_pair hN hc ep ![f₁.toCc, f₂.toCc, g₁.toCc, g₂.toCc]).const_mul hN (-(Complex.I * ℓ) * cp)).add hN
      ((Sm.eapprox_pair hN hc em ![f₁.toCc, f₂.toCc, g₁.toCc, g₂.toCc]).const_mul hN (Complex.I * ℓ * cm))).add hN
      ((h.eapprox_kin hN hc e f₁ f₂ g₁ g₂).const_mul hN (-1))).add hN
      ((((hT 0).const_mul hN (-1)).add hN ((hT 1).const_mul hN (-1))).add hN (hT 2) |>.add hN (hT 3))).congr fun U => ?_
    rw [hF]
    simp only
    rw [h.weak_limit W φ (hw _ _ _ _)]
    simp only [toCc_trS, hp.pairFn_eq, hm.pairFn_eq, tr_vec4]
    ring
  -- vanishing on an open set of translations
  obtain ⟨ρ₁, h₁, H₁⟩ := exists_support_ball f₁.toCc
  obtain ⟨ρ₂, h₂, H₂⟩ := exists_support_ball f₂.toCc
  obtain ⟨ρ₃, h₃, H₃⟩ := exists_support_ball g₁.toCc
  obtain ⟨ρ₄, h₄, H₄⟩ := exists_support_ball g₂.toCc
  obtain ⟨b, hb⟩ := exists_far hd (2 * (ρ₁ + ρ₂ + ρ₃ + ρ₄) + 2 + |R|)
  have hF0 : F = 0 := by
    refine happ.eq_zero hN' (joinR ![0, b, 0, b]) one_pos fun U hU => ?_
    have hU' : ∀ k, ‖prR k U - (![0, b, 0, b] : Fin 4 → Space d) k‖ ≤ 1 := fun k => by
      have h5 := norm_prR_sub_le k U (joinR ![0, b, 0, b])
      rw [prR_joinR] at h5
      rw [mem_ball, dist_eq_norm] at hU
      exact h5.trans hU.le
    have hb' : 2 * (ρ₁ + ρ₂ + ρ₃ + ρ₄) + 2 + |R| < ‖b - 0‖ := by rwa [sub_zero]
    simp only [hF]
    rw [S.pairL_eq_zero W, S.pairL_eq_zero W, map_zero, sub_zero]
    · intro z x hz hx
      exact far_of ((H₃ _ hz).trans (by linarith)) ((H₄ _ hx).trans (by linarith)) (hU' 2) (hU' 3) hb'
    · intro z x hz hx
      exact far_of ((H₁ _ hz).trans (by linarith)) ((H₂ _ hx).trans (by linarith)) (hU' 0) (hU' 1) hb'
  have h6 := congrFun hF0 (joinR fun _ => 0)
  simp only [hF, prR_joinR, toCc_trS, tr_zero] at h6
  exact h6

end MState

end NYMomentum.F

end
