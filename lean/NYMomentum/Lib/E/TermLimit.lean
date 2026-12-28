module

public import NYMomentum.Lib.E.Terms
public import NYMomentum.Lib.F.CcFourier

/-!
# Limits of the mollified terms at a fixed scale

If the averaged word functionals converge, then the mollified pair term and third-particle term
converge at every fixed scale of the mollifier.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {R : ℝ} {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)] {Γ : ∀ j, DensityMatrix d (Ls j)}
  {θ : Word d → ℂ}

/-- The norm of a translated mollifier does not depend on the centre. -/
theorem norm_ccLp_at (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (z : Space d) :
    ‖ccLp (φ.at η z)‖ = ‖ccLp (φ.at η 0)‖ := by
  rw [F.mollifier_at_eq_tr, F.norm_ccLp_tr]

/-- **The pair term converges** at every scale. -/
theorem tendsto_pairTerm (hθ : ∀ w, Tendsto (fun j => (Γ j).avgWord w) atTop (𝓝 (θ w)))
    (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (f₁ f₂ g₁ g₂ : Cc d) :
    Tendsto (fun j => pairTerm (Γ j).avgWord W φ η f₁ f₂ g₁ g₂) atTop
      (𝓝 (pairTerm θ W φ η f₁ f₂ g₁ g₂)) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_W W
  set K : ℝ := ‖ccLp g₁‖ * (‖ccLp g₂‖ * (B * ‖ccLp f₂‖ * ‖ccLp (φ.at η 0)‖))
  have hK : 0 ≤ K := by positivity
  unfold pairTerm
  refine tendsto_integral_of_dominated_convergence (fun z => ‖f₁.1 z‖ * K) (fun j => ?_)
    ((f₁.2.1.integrable_of_hasCompactSupport f₁.2.2).norm.mul_const K)
    (fun j => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => (hθ _).const_mul _)
  · have hc : Continuous fun z : Space d => conj (f₁.1 z) * (Γ j).avgWord
        [(true, g₁), (true, g₂), (false, W.mulAt z f₂), (false, φ.at η z)] := by
      simp_rw [pair_word]
      exact continuous_avg (Γ j) (continuous_opP W φ η f₁ f₂ g₁ g₂)
    exact hc.aestronglyMeasurable
  · rw [norm_mul, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left ((norm_avgWord_le _ _).trans ?_) (norm_nonneg _)
    simp only [wnorm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      norm_ccLp_at]
    simp only [K]
    gcongr
    exact norm_ccLp_mulAt_le W hB z f₂

/-- **The third-particle term converges** at every scale. -/
theorem tendsto_thirdTerm (hθ : ∀ w, Tendsto (fun j => (Γ j).avgWord w) atTop (𝓝 (θ w)))
    (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (f₁ f₂ g₁ g₂ : Cc d) :
    Tendsto (fun j => thirdTerm (Γ j).avgWord W φ η f₁ f₂ g₁ g₂) atTop
      (𝓝 (thirdTerm θ W φ η f₁ f₂ g₁ g₂)) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_W W
  obtain ⟨r, -, -, -, hr⟩ := exists_radius W f₁ f₂
  set a := ‖ccLp (φ.at η 0)‖
  set K : ℝ := a * (‖ccLp g₁‖ * (‖ccLp g₂‖ * (‖ccLp f₂‖ * (B * ‖ccLp f₁‖ * a)))) +
    a * (‖ccLp g₁‖ * (‖ccLp g₂‖ * (B * ‖ccLp f₂‖ * (‖ccLp f₁‖ * a))))
  have hK : 0 ≤ K := by positivity
  unfold thirdTerm
  refine tendsto_integral_of_dominated_convergence
    ((Metric.closedBall (0 : Space d) r).indicator fun _ => K) (fun j => ?_)
    ((integrable_indicator_iff measurableSet_closedBall).2
      (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)))
    (fun j => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => (hθ _).add (hθ _))
  · have hc : Continuous fun z : Space d => (Γ j).avgWord [(true, φ.at η z), (true, g₁), (true, g₂),
        (false, f₂), (false, W.mulAt z f₁), (false, φ.at η z)] +
        (Γ j).avgWord [(true, φ.at η z), (true, g₁), (true, g₂), (false, W.mulAt z f₂), (false, f₁),
        (false, φ.at η z)] := by
      simp_rw [third_word]
      exact continuous_avg (Γ j) (continuous_opT W φ η f₁ f₂ g₁ g₂)
    exact hc.aestronglyMeasurable
  · refine (norm_add_le _ _).trans ((add_le_add (norm_avgWord_le _ _) (norm_avgWord_le _ _)).trans ?_)
    simp only [wnorm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      norm_ccLp_at]
    by_cases hz : z ∈ Metric.closedBall (0 : Space d) r
    · rw [Set.indicator_of_mem hz]
      simp only [K]
      have h1 := norm_ccLp_mulAt_le W hB z f₁
      have h2 := norm_ccLp_mulAt_le W hB z f₂
      gcongr
    · rw [Set.indicator_of_notMem hz]
      rw [mem_closedBall_zero_iff, not_le] at hz
      rw [ccLp_zero (hr z hz.le).2.1, ccLp_zero (hr z hz.le).2.2]
      simp

/-- **The kinetic term converges.** -/
theorem tendsto_kinTerm (hθ : ∀ w, Tendsto (fun j => (Γ j).avgWord w) atTop (𝓝 (θ w)))
    (f₁ f₂ g₁ g₂ : CcSmooth d) :
    Tendsto (fun j => kinTerm (Γ j).avgWord f₁ f₂ g₁ g₂) atTop (𝓝 (kinTerm θ f₁ f₂ g₁ g₂)) :=
  ((((hθ _).neg.sub (hθ _)).add (hθ _)).add (hθ _)).const_mul _

end NYMomentum.E

end
