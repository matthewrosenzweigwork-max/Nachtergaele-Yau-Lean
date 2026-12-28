module

public import NYMomentum.Lib.H.CovPull
public import NYMomentum.Lib.H.Doubling
public import NYMomentum.Lib.H.UniformApprox
public import NYMomentum.Lib.G.Corner
public import NYMomentum.Lib.G.LPairMain

/-!
# The interaction factor of the rectangle

The mixed difference of the averaged pair potential over the four corners is an average of the
continuous function `wmix`, which vanishes on an open set but not identically.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} {n : ℕ} {R : ℝ}

theorem integral_mixed {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : Bool → Bool → α → ℝ}
    (h : ∀ i j, Integrable (f i j) μ) :
    ∫ x, G.mixed (fun i j => f i j x) ∂μ = G.mixed fun i j => ∫ x, f i j x ∂μ := by
  have h1 : Integrable (fun x => f false false x - f false true x) μ := (h _ _).sub (h _ _)
  have h2 : Integrable (fun x => f false false x - f false true x - f true false x) μ :=
    h1.sub (h _ _)
  simp only [G.mixed]
  rw [integral_add h2 (h _ _), integral_sub h1 (h _ _), integral_sub (h _ _) (h _ _)]

section

variable [Fact (0 < L)]

/-- The mixed difference of the interaction between the doubled particles. -/
@[expose] noncomputable def wmix (W : Interaction d R) (hn : 2 ≤ n) (Y : Config d L (n + 2)) : ℝ :=
  G.mixed fun i j => W.periodic L (Y (G.cx hn i) - Y (G.cy hn j))

end

/-- The particle of which a label is a copy. -/
@[expose] def orig (hn : 2 ≤ n) (l : Fin (n + 2)) : Fin n :=
  if h : (l : ℕ) < n then ⟨l, h⟩ else if (l : ℕ) = n then ⟨0, by omega⟩ else ⟨1, by omega⟩

theorem orig_corner (hn : 2 ≤ n) (i j : Bool) (k : Fin n) : orig hn (G.corner hn i j k) = k := by
  refine Fin.ext ?_
  have hk := k.2
  have h1 := corner_val hn i j k
  have h2 : (orig hn (G.corner hn i j k) : ℕ) = if (G.corner hn i j k : ℕ) < n then
      (G.corner hn i j k : ℕ) else if (G.corner hn i j k : ℕ) = n then 0 else 1 := by
    unfold orig
    split_ifs <;> rfl
  rw [h2, h1]
  split_ifs <;> omega

/-- The shift of all labels induced by a shift of the particles. -/
@[expose] noncomputable def hat (hn : 2 ≤ n) (θ : Fin n → Fin d → ℝ) :
    EuclideanSpace ℝ (Fin ((n + 2) * d)) :=
  (unflE (n + 2) d).symm fun l => θ (orig hn l)

theorem unfl_hat (hn : 2 ≤ n) (θ : Fin n → Fin d → ℝ) (l : Fin (n + 2)) :
    unfl (hat hn θ) l = θ (orig hn l) :=
  congrFun ((unflE (n + 2) d).apply_symm_apply fun l => θ (orig hn l)) l

theorem continuous_hat (hn : 2 ≤ n) : Continuous (hat hn : (Fin n → Fin d → ℝ) → _) :=
  (unflE (n + 2) d).symm.continuous.comp (continuous_pi fun _ => continuous_apply _)

theorem cov_sub_hat (hn : 2 ≤ n) (θ : Fin n → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin ((n + 2) * d)))
    (i j : Bool) : cov d L (n + 2) (y - hat hn θ) ∘ G.corner hn i j =
      cov d L (n + 2) y ∘ G.corner hn i j - D.cover d L n θ := by
  funext k a
  have h1 : unfl (y - hat hn θ) (G.corner hn i j k) a = unfl y (G.corner hn i j k) a - θ k a := by
    change unfl y (G.corner hn i j k) a - unfl (hat hn θ) (G.corner hn i j k) a = _
    rw [unfl_hat, orig_corner]
  change ((unfl (y - hat hn θ) (G.corner hn i j k) a : ℝ) : AddCircle L) = _
  rw [h1]
  exact AddCircle.coe_sub L _ _

variable [Fact (0 < L)]

/-- The mixed difference of the pair potential. -/
theorem mixed_pairPotential (W : Interaction d R) (hn : 2 ≤ n) (Y : Config d L (n + 2)) :
    G.mixed (fun i j => pairPotential W (Y ∘ G.corner hn i j)) = wmix W hn Y :=
  G.mixed_two hn fun k l => W.periodic L (Y k - Y l)

theorem continuous_wmix (W : Interaction d R) (hn : 2 ≤ n) :
    Continuous (wmix (L := L) W hn) := by
  have h (i j : Bool) : Continuous fun Y : Config d L (n + 2) =>
      W.periodic L (Y (G.cx hn i) - Y (G.cy hn j)) :=
    (A.continuous_periodic W).comp ((continuous_apply _).sub (continuous_apply _))
  have h1 := h false false
  have h2 := h false true
  have h3 := h true false
  have h4 := h true true
  unfold wmix G.mixed
  fun_prop

/-- The factor in front of the product of the four wave functions is an average of `wmix`. -/
theorem mixed_avgPot (W : Interaction d R) (hn : 2 ≤ n) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin ((n + 2) * d))) :
    G.mixed (fun i j => avgPot W σ (cov d L (n + 2) y ∘ G.corner hn i j)) =
      ∫ s : Cube n d, wmix W hn (cov d L (n + 2) (y - hat hn (sh σ s))) := by
  have hint (i j : Bool) : Integrable (fun s : Cube n d =>
      pairPotential W (cov d L (n + 2) y ∘ G.corner hn i j - D.cover d L n (sh σ s))) volume := by
    have hc : Continuous fun s : Cube n d =>
        pairPotential W (cov d L (n + 2) y ∘ G.corner hn i j - D.cover d L n (sh σ s)) :=
      (A.continuous_pairPotential W).comp
        (continuous_const.sub (D.continuous_cover.comp (continuous_sh σ)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e (s : Cube n d) : wmix W hn (cov d L (n + 2) (y - hat hn (sh σ s))) =
      G.mixed fun i j =>
        pairPotential W (cov d L (n + 2) y ∘ G.corner hn i j - D.cover d L n (sh σ s)) := by
    rw [← mixed_pairPotential]
    simp only [cov_sub_hat]
  simp only [e]
  exact (integral_mixed hint).symm

/-- The averages are local. -/
theorem eventually_mixed_avgPot (W : Interaction d R) (hn : 2 ≤ n) {σ : ℕ → ℝ} (hσ0 : ∀ i, 0 ≤ σ i)
    (hσ : Tendsto σ atTop (𝓝 0)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ i in atTop, ∀ (y : EuclideanSpace ℝ (Fin ((n + 2) * d))) (v : ℂ) (e : ℝ),
      (∀ z ∈ Metric.ball y ρ, ‖(wmix W hn (cov d L (n + 2) z) : ℂ) - v‖ ≤ e) →
      ‖((G.mixed fun k j => avgPot W (σ i) (cov d L (n + 2) y ∘ G.corner hn k j) : ℝ) : ℂ) - v‖
        ≤ e := by
  have hc1 : Continuous fun s : Cube n d => hat hn (sh 1 s) := (continuous_hat hn).comp (continuous_sh 1)
  obtain ⟨H, hH⟩ := isCompact_univ.exists_bound_of_continuousOn hc1.continuousOn
  have hsc (r : ℝ) (s : Cube n d) : hat hn (sh r s) = r • hat hn (sh 1 s) := by
    rw [hat, hat, ← map_smul]
    congr 1
    funext l i
    simp [sh]
  have hlim : Tendsto (fun i => σ i * H) atTop (𝓝 0) := by simpa using hσ.mul_const H
  filter_upwards [hlim.eventually_lt_const hρ] with i hi y v e he
  have hcc : Continuous fun s : Cube n d =>
      (wmix W hn (cov d L (n + 2) (y - hat hn (sh (σ i) s))) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_wmix W hn).comp (continuous_cov.comp
      (continuous_const.sub ((continuous_hat hn).comp (continuous_sh _)))))
  have h1 : ((G.mixed fun k j => avgPot W (σ i) (cov d L (n + 2) y ∘ G.corner hn k j) : ℝ) : ℂ) - v =
      ∫ s : Cube n d, ((wmix W hn (cov d L (n + 2) (y - hat hn (sh (σ i) s))) : ℂ) - v) := by
    rw [mixed_avgPot, ← integral_complex_ofReal, integral_sub
      (hcc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _)]
    simp
  rw [h1]
  have h2 := norm_integral_le_of_norm_le_const (μ := (volume : Measure (Cube n d))) (C := e)
    (f := fun s : Cube n d => (wmix W hn (cov d L (n + 2) (y - hat hn (sh (σ i) s))) : ℂ) - v)
    (Eventually.of_forall fun s => he _ ?_)
  · simpa using h2
  · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hsc, norm_smul,
      Real.norm_of_nonneg (hσ0 i)]
    exact (mul_le_mul_of_nonneg_left (hH s (Set.mem_univ s)) (hσ0 i)).trans_lt hi

omit [Fact (0 < L)] in
theorem surjective_cov : Function.Surjective (cov d L (n + 2)) :=
  (D.isOpenQuotientMap_cover d L (n + 2)).surjective.comp (unflE (n + 2) d).surjective

/-- The interaction factor vanishes on a ball. -/
theorem exists_ball_wmix (W : Interaction d R) (hW : Standing W L) (hn : 2 ≤ n) :
    ∃ x₀ : EuclideanSpace ℝ (Fin ((n + 2) * d)), ∃ r > 0, ∀ y ∈ Metric.ball x₀ r,
      wmix W hn (cov d L (n + 2) y) = 0 := by
  obtain ⟨v, hv⟩ := G.exists_mem_farSet (L := L) (R := R) hW.dim hW.range
  have hO : IsOpen {Y : Config d L (n + 2) | ∀ i j, Y (G.cx hn i) - Y (G.cy hn j) ∈
      G.farSet d L R} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have hc : Continuous fun Y : Config d L (n + 2) => Y (G.cx hn i) - Y (G.cy hn j) :=
      (continuous_apply _).sub (continuous_apply _)
    exact G.isOpen_farSet.preimage hc
  obtain ⟨Y, h1, h2⟩ := G.exists_corners (n := n) hn (fun _ => (0 : Torus d L)) fun _ => v
  obtain ⟨x₀, rfl⟩ := surjective_cov Y
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hO.preimage (continuous_cov (d := d) (L := L))) x₀
    (fun i j => by rw [h1, h2, zero_sub]; exact G.neg_mem_farSet hv)
  refine ⟨x₀, r, hr, fun y hy => ?_⟩
  have h3 (i j : Bool) : W.periodic L (cov d L (n + 2) y (G.cx hn i) -
      cov d L (n + 2) y (G.cy hn j)) = 0 := by
    obtain ⟨k, hk⟩ := hb hy i j
    exact G.periodic_eq_zero W k hk
  simp only [wmix, G.mixed, h3]
  simp

/-- The interaction factor does not vanish identically. -/
theorem exists_wmix_ne_zero (W : Interaction d R) (hW : Standing W L) (hn : 2 ≤ n) :
    ∃ x₁ : EuclideanSpace ℝ (Fin ((n + 2) * d)), wmix W hn (cov d L (n + 2) x₁) ≠ 0 := by
  obtain ⟨v, k, hk⟩ := G.exists_mem_farSet (L := L) (R := R) hW.dim hW.range
  obtain ⟨w, hw⟩ := G.exists_periodic_ne_zero (L := L) W hW.ne_zero hW.range
  obtain ⟨Y, h1, h2⟩ := G.exists_corners (n := n) hn (fun i => if i then v else w)
    fun j => if j then w + v else 0
  obtain ⟨x₁, rfl⟩ := surjective_cov Y
  refine ⟨x₁, ?_⟩
  have hv0 := G.periodic_eq_zero W k hk
  simp only [wmix, G.mixed, h1, h2, ite_true, Bool.false_eq_true, ite_false, sub_zero,
    sub_add_cancel_left, sub_add_cancel_right, A.periodic_neg, hv0]
  intro h
  exact hw (by linarith)

end NYMomentum.H

end
