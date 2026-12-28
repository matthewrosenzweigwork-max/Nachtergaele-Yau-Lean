module

public import NYMomentum.Defs.Lift1
public import NYMomentum.Lib.I.Bump
public import NYMomentum.Lib.I.Division

/-!
# `p:free`(ii), analyticity (tex 2627-2632)

If the multipliers are smooth and one exponential moment of the free local Gibbs state is finite, the
multipliers are real analytic.
-/

open MeasureTheory Filter Topology ENNReal
open scoped InnerProductSpace ComplexConjugate ContDiff

public section

namespace NYMomentum.I

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {βs : ℝ}

/-- The scaling map on the covering space. -/
theorem scaleMap_cover (x : Fin d → ℝ) :
    C.scaleMap d L (D.cover d L 1 (fun _ i => L * x i) 0) = fun i => (x i : AddCircle (1 : ℝ)) := by
  have hL : L ≠ 0 := (Fact.out : (0 : ℝ) < L).ne'
  rw [C.scaleMap_eq]
  funext i
  refine (AddCircle.homeomorphAddCircle_apply_mk L 1 hL one_ne_zero (L * x i)).trans ?_
  congr 1
  field_simp

/-- A smooth multiplier with an analytic product is analytic. -/
theorem analytic_of_product {g : Torus d 1 → ℝ} (hg : ContDiff ℝ ∞ (lift1 g)) {E F : Config d L 1 → ℂ}
    (hE : IsAnalytic E) (hE0 : E ≠ 0) (hF : IsAnalytic F)
    (h : ∀ᵐ X : Config d L 1, (g (C.scaleMap d L (X 0)) : ℂ) * E X = F X) :
    AnalyticOnNhd ℝ (lift1 g) Set.univ := by
  have hL : L ≠ 0 := (Fact.out : (0 : ℝ) < L).ne'
  have hgc : Continuous g := continuous_of_lift hg.continuous
  have h1 : Continuous fun X : Config d L 1 => (g (C.scaleMap d L (X 0)) : ℂ) * E X := by
    have h0 : Continuous fun X : Config d L 1 => X 0 := continuous_apply 0
    have h3 : Continuous fun X : Config d L 1 => (g (C.scaleMap d L (X 0)) : ℂ) :=
      Complex.continuous_ofReal.comp (hgc.comp (C.continuous_scaleMap.comp h0))
    exact h3.mul (G.an_continuous hE)
  have h2 := (h1.ae_eq_iff_eq volume (G.an_continuous hF)).1 h
  let c : (Fin d → ℝ) →L[ℝ] (Fin 1 → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun _ => L • ContinuousLinearMap.id ℝ _
  have hcv (x : Fin d → ℝ) : c x = fun _ i => L * x i := rfl
  have hEc : AnalyticOnNhd ℝ (lift E ∘ c) Set.univ :=
    AnalyticOnNhd.comp hE (c.analyticOnNhd _) (Set.mapsTo_univ _ _)
  have hFc : AnalyticOnNhd ℝ (lift F ∘ c) Set.univ :=
    AnalyticOnNhd.comp hF (c.analyticOnNhd _) (Set.mapsTo_univ _ _)
  have hz : ContDiff ℝ ∞ fun x => ((lift1 g x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hg
  have hne : ∃ x, (lift E ∘ c) x ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hE0 (funext fun X => ?_)
    obtain ⟨x, rfl⟩ := (D.isOpenQuotientMap_cover d L 1).surjective X
    have h3 := hc (L⁻¹ • x 0)
    have h4 : c (L⁻¹ • x 0) = x := by
      funext i j
      rw [Subsingleton.elim i 0, hcv]
      simp [hL]
    rw [Function.comp_apply, h4] at h3
    exact h3
  have h5 (x : Fin d → ℝ) : ((lift1 g x : ℝ) : ℂ) * (lift E ∘ c) x = (lift F ∘ c) x := by
    have h6 := congrFun h2 (D.cover d L 1 (c x))
    simp only [hcv, scaleMap_cover] at h6
    exact h6
  intro x _
  exact (Complex.reCLM.analyticAt _).comp (analyticAt_of_mul hFc hEc hz h5 hne x)

/-- **`p:free`(ii), analyticity.** -/
theorem free_analytic (hd : 1 ≤ d) (hβ : 0 < βs) (m : Multipliers d 1 βs)
    (Γ : DensityMatrix d L) (hΓ : IsLocalGibbs hβ (freeInteraction d) (m.scale L) Γ) {a t : ℝ}
    (ha : 0 < a) (hM : (Γ.evolve (freeInteraction d) t).M a < (⊤ : ℝ≥0∞))
    (hs : ContDiff ℝ ∞ (lift1 m.ζ) ∧ ContDiff ℝ ∞ (lift1 m.ξ) ∧ ContDiff ℝ ∞ (lift1 m.β)) :
    AnalyticOnNhd ℝ (lift1 m.ζ) Set.univ ∧ AnalyticOnNhd ℝ (lift1 m.ξ) Set.univ ∧
      AnalyticOnNhd ℝ (lift1 m.β) Set.univ := by
  rw [M_evolve_free] at hM
  obtain ⟨E, Fβ, Fζ, Fξ, hE, hE0, hFβ, hFζ, hFξ, eβ, eζ, eξ⟩ :=
    exists_products hd hβ (m.scale L) hΓ ha hM
  refine ⟨analytic_of_product hs.1 hE hE0 hFζ eζ, ?_, analytic_of_product hs.2.2 hE hE0 hFβ eβ⟩
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ)
  have h1 (i : Fin d) : AnalyticOnNhd ℝ (lift1 fun x => (m.ξ x).ofLp i) Set.univ :=
    analytic_of_product (g := fun x => (m.ξ x).ofLp i)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
        e.toContinuousLinearMap).contDiff.comp hs.2.1) hE hE0 (hFξ i) (eξ i)
  intro x _
  have h2 : AnalyticAt ℝ (fun y (i : Fin d) => (lift1 m.ξ y).ofLp i) x :=
    analyticAt_pi_iff.2 fun i => h1 i x trivial
  exact (e.symm.toContinuousLinearMap.analyticAt _).comp h2

end NYMomentum.I

end
