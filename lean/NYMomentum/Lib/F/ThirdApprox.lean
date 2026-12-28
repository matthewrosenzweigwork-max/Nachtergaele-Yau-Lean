module

public import NYMomentum.Lib.F.Approx

/-!
# Exponential approximation of the interaction with the other particles

After the change of variables `z = x₁ + y` (tex 1784-1812) the projected expression is entire in the four translations, and the integral over the
bounded set of `y` keeps the bounds.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.F

open Shared

variable {d : ℕ}

theorem continuous_cut (N : ℝ) (φ : C(KB d N, ℂ)) : Continuous fun u : Sym d => cut N u φ := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖φ‖₊) fun u v => ?_).continuous
  have e : cut N u φ - cut N v φ = cut N (u - v) φ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (cut N u φ) (cut N v φ), coeFn_cut N u φ, coeFn_cut N v φ, coeFn_cut N (u - v) φ,
      Lp.coeFn_sub u v] with ξ h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply, mul_sub]
  rw [dist_eq_norm, dist_eq_norm, e, mul_comm, coe_nnNorm]
  exact ((cut N (u - v)).le_opNorm φ).trans (by gcongr; exact norm_cut_le _ _)

theorem continuous_ccLp_tr_of {X : Type*} [TopologicalSpace X] {F : X → Cc d} (h : Continuous fun x => ccLp (F x)) (a : Space d) :
    Continuous fun x => ccLp (tr a (F x)) := by
  simp only [ccLp_tr]
  exact (LinearIsometryEquiv.continuous _).comp h

namespace MState

variable {κ : Measure (Space d)} (S : MState κ)

theorem continuous_Q {X : Type*} [TopologicalSpace X] {F : X → Fin 4 → Cc d} (hF : ∀ k, Continuous fun x => ccLp (F x k))
    {v : X → S.H} (hv : Continuous v) : Continuous fun x => S.Q (F x) (v x) := by
  have h : ∀ k, Continuous fun x => S.an (fs (F x k)) := fun k => S.an.continuous.comp (continuous_fs_of (hF k))
  exact ((h 3).clm_apply ((h 2).clm_apply hv)).inner ((h 1).clm_apply ((h 0).clm_apply hv))

theorem norm_Q_le {f : Fin 4 → Cc d} {C : ℝ} (hC : 0 ≤ C) (h2 : ∀ k, ‖ccLp (f k)‖ ≤ C) (v : S.H) :
    ‖S.Q f v‖ ≤ C ^ 4 * ‖v‖ ^ 2 := by
  have hb : ∀ k l, ‖S.an (fs (f k)) (S.an (fs (f l)) v)‖ ≤ C ^ 2 * ‖v‖ := by
    intro k l
    refine (S.norm_an_an_le _ _ v).trans ?_
    rw [sq, norm_fs, norm_fs]
    gcongr
    exacts [h2 k, h2 l]
  calc _ ≤ (C ^ 2 * ‖v‖) * (C ^ 2 * ‖v‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul (hb 3 2) (hb 1 0) (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- the entire approximation of the integrand -/
@[expose] noncomputable def thirdC (N : ℝ) (h : Fin 4 → Space d → Cc d) (w : Fin 4) (y : Space d) (z : EuclideanSpace ℂ (Fin (4 * d))) : ℂ :=
  S.ev (S.cr (cut N (wave N (-y)) (EN N ((-prC w) z))) * S.mid N (fun k => h k y) z * S.an (cut N (wave N y) (EN N (prC w z))))

theorem thirdC_realPt (N : ℝ) (h : Fin 4 → Space d → Cc d) (w : Fin 4) (y : Space d) (U : EuclideanSpace ℝ (Fin (4 * d))) :
    S.thirdC N h w y (realPt U) = S.ev (S.cr (wave N (-(prR w U + y))) * S.mid N (fun k => h k y) (realPt U) *
      S.an (wave N (prR w U + y))) := by
  rw [thirdC, prC_realPt, prC_neg_realPt, cut_wave, cut_wave, neg_add]

theorem hgrow_thirdC {N : ℕ → ℝ} (hN : ∀ i, 0 ≤ N i) {h : Fin 4 → Space d → Cc d} {C : ℝ} (hC : 0 ≤ C)
    (h2 : ∀ k y, ‖ccLp (h k y)‖ ≤ C) (w : Fin 4) :
    HGrow (fun p : ℕ × Space d => N p.1) fun p z => S.thirdC (N p.1) h w p.2 z := by
  obtain ⟨A, hA, hA'⟩ := norm_oneN_le d one_pos
  have hn : ∀ p : ℕ × Space d, 0 ≤ N p.1 := fun p => hN p.1
  have hw : ∀ (p : ℕ × Space d) (x : Space d), ‖wave (N p.1) x‖ ≤ (A + 1) * Real.exp ((A + 1) * N p.1) := by
    intro p x
    have h3 := hA' (N p.1) (hn p)
    calc ‖wave (N p.1) x‖ ≤ A * Real.exp (1 * N p.1) := (norm_wave_le _ _).trans (by linarith)
      _ ≤ (A + 1) * Real.exp ((A + 1) * N p.1) := by
        have := hn p
        gcongr
        · linarith
        · linarith
  have h3 := hgrow_cut hn (by positivity) (fun p => hw p (-p.2)) (-prC w) S.cr
  have h4 := hgrow_cut hn (by positivity) (fun p => hw p p.2) (prC w) S.an
  have h5 := S.hgrow_mid hn (f := fun p k => h k p.2) hC fun p k => h2 k p.2
  exact ((h3.mul hn h5).mul hn h4).clm hn S.ev

theorem continuous_thirdC (N : ℝ) {h : Fin 4 → Space d → Cc d} (hcont : ∀ k, Continuous fun y => ccLp (h k y)) (w : Fin 4)
    (z : EuclideanSpace ℂ (Fin (4 * d))) : Continuous fun y => S.thirdC N h w y z := by
  have hs : ∀ k φ, Continuous fun y => S.an (cut N (fs (h k y)) φ) := fun k φ =>
    S.an.continuous.comp ((continuous_cut N φ).comp (continuous_fs_of (hcont k)))
  have ht : ∀ k φ, Continuous fun y => S.cr (cut N (ft (h k y)) φ) := fun k φ =>
    S.cr.continuous.comp ((continuous_cut N φ).comp (continuous_ft_of (hcont k)))
  have h1 : ∀ φ, Continuous fun y => S.cr (cut N (wave N (-y)) φ) := fun φ =>
    S.cr.continuous.comp ((continuous_cut N φ).comp ((continuous_wave N).comp continuous_neg))
  have h2 : ∀ φ, Continuous fun y => S.an (cut N (wave N y) φ) := fun φ =>
    S.an.continuous.comp ((continuous_cut N φ).comp (continuous_wave N))
  exact S.ev.continuous.comp (((h1 _).mul (((ht 2 _).mul (ht 3 _)).mul ((hs 1 _).mul (hs 0 _)))).mul (h2 _))

variable [IsFiniteMeasure κ]

/-- **The terms of `J`** are exponentially approximated functions of the four translations (1763-1812). -/
theorem eapprox_third {N : ℕ → ℝ} (hN : ∀ i, 0 ≤ N i) {C' c : ℝ} (hc : 0 < c)
    (herr : ∀ i, err κ (N i) ≤ C' * Real.exp (-c * N i)) {h : Fin 4 → Space d → Cc d}
    (hcont : ∀ k, Continuous fun y => ccLp (h k y)) {C : ℝ} (hC : 0 ≤ C) (h2 : ∀ k y, ‖ccLp (h k y)‖ ≤ C)
    (h1 : ∀ k y, n1 (h k y) ≤ C) (m : Measure (Space d)) [IsFiniteMeasure m] (w : Fin 4) :
    EApprox N fun U => ∫ y, S.Q (fun k => tr (prR k U) (h k y)) (S.vec (prR w U + y)) ∂m := by
  refine ⟨fun i z => ∫ y, S.thirdC (N i) h w y z ∂m,
    HGrow.integral hN (S.hgrow_thirdC hN hC h2 w) fun i z => (S.continuous_thirdC (N i) hcont w z).aestronglyMeasurable,
    6 * C ^ 4 * √(κ.real Set.univ) * C' * m.real Set.univ, c, hc, fun i U => ?_⟩
  have hb : ∀ y, ‖S.thirdC (N i) h w y (realPt U) - S.Q (fun k => tr (prR k U) (h k y)) (S.vec (prR w U + y))‖ ≤
      6 * C ^ 4 * √(κ.real Set.univ) * err κ (N i) := by
    intro y
    rw [S.thirdC_realPt]
    exact S.norm_ev_third_sub_le (N i) (f := fun k => h k y) hC (fun k => h2 k y) (fun k => h1 k y) U (prR w U + y)
  have hQc : Continuous fun y => S.Q (fun k => tr (prR k U) (h k y)) (S.vec (prR w U + y)) :=
    S.continuous_Q (F := fun y k => tr (prR k U) (h k y)) (fun k => continuous_ccLp_tr_of (hcont k) _)
      (S.continuous_vec.comp (continuous_const.add continuous_id))
  have hQb : ∀ y, ‖S.Q (fun k => tr (prR k U) (h k y)) (S.vec (prR w U + y))‖ ≤ C ^ 4 * √(κ.real Set.univ) ^ 2 := by
    intro y
    have h3 := S.norm_Q_le (f := fun k => tr (prR k U) (h k y)) hC (fun k => by rw [norm_ccLp_tr]; exact h2 k y)
      (S.vec (prR w U + y))
    rwa [S.norm_vec] at h3
  have hQi := Integrable.of_bound (μ := m) hQc.aestronglyMeasurable _ (Eventually.of_forall hQb)
  have hdi := Integrable.of_bound (μ := m) ((S.continuous_thirdC (N i) hcont w (realPt U)).sub hQc).aestronglyMeasurable _
    (Eventually.of_forall hb)
  have hTi : Integrable (fun y => S.thirdC (N i) h w y (realPt U)) m := by
    refine (hdi.add hQi).congr (Eventually.of_forall fun y => ?_)
    simp
  rw [← integral_sub hTi hQi]
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hb)).trans ?_
  calc 6 * C ^ 4 * √(κ.real Set.univ) * err κ (N i) * m.real Set.univ
      ≤ 6 * C ^ 4 * √(κ.real Set.univ) * (C' * Real.exp (-c * N i)) * m.real Set.univ := by gcongr; exact herr i
    _ = _ := by ring

end MState

end NYMomentum.F

end
