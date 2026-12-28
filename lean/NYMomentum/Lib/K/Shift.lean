module

public import NYMomentum.Lib.K.Translation

/-!
# Translates of boxed test functions

The first order expansion in `L²` of a boxed test function under a small translation, uniformly in
the box.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ}

/-- The unit vector in direction `i`. -/
def ei (i : Fin d) : Space d := EuclideanSpace.single i 1

theorem norm_smul_ei {h : ℝ} (hh : 0 ≤ h) (i : Fin d) : ‖h • ei i‖ = h := by
  rw [norm_smul, ei, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg hh]

/-- Representatives of small vectors. -/
theorem rep_cl {L : ℝ} [Fact (0 < L)] {x : Space d} (hx : x ∈ cube d L) : rep (cl L x) = x := by
  ext i
  have h : x.ofLp i ∈ Set.Ico (-(L / 2)) (-(L / 2) + L) := by
    have := hx i
    rw [show -(L / 2) + L = L / 2 by ring]
    exact this
  change ((AddCircle.equivIco L (-(L / 2)) ((x.ofLp i : ℝ) : AddCircle L)) : ℝ) = x.ofLp i
  rw [AddCircle.equivIco_coe_eq h]

/-- The first order expansion on `ℝ^d`. -/
theorem exists_step (f : CcSmooth d) (i : Fin d) {η : ℝ} (hη : 0 < η) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ h₀ → ∀ x : Space d,
      ‖f.toCc.1 (x - h • ei i) - f.toCc.1 x + (h : ℂ) * (dCc f i).1 x‖ ≤ η * h := by
  have hu : UniformContinuous (dCc f i).1 :=
    (dCc f i).2.2.uniformContinuous_of_continuous (dCc f i).2.1
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hu η hη
  refine ⟨δ / 2, by positivity, fun h hh0 hh x => ?_⟩
  have hdiff : Differentiable ℝ f.1 := f.2.1.differentiable (by simp)
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f.1 (x - t • ei i) + (t : ℂ) * (dCc f i).1 x)
      (-(dCc f i).1 (x - t • ei i) + (dCc f i).1 x) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x - t • ei i) (-ei i) t := by
      simpa using ((hasDerivAt_id t).smul_const (ei i)).const_sub x
    have h2 := (hdiff (x - t • ei i)).hasFDerivAt.comp_hasDerivAt t h1
    rw [map_neg] at h2
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * (dCc f i).1 x) ((dCc f i).1 x) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ((dCc f i).1 x)
    exact h2.add h3
  have key := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le (C := η)
    (fun t _ => (hder t).hasDerivWithinAt) (fun t ht => ?_)
    (Set.left_mem_Icc.2 hh0) (Set.right_mem_Icc.2 hh0)
  · rw [sub_zero, Real.norm_of_nonneg hh0] at key
    refine le_trans (le_of_eq ?_) key
    congr 1
    simp only [zero_smul, sub_zero, Complex.ofReal_zero, zero_mul, add_zero]
    change f.1 (x - h • ei i) - f.1 x + _ = _
    ring
  · have h4 : dist x (x - t • ei i) < δ := by
      rw [dist_eq_norm, sub_sub_cancel, norm_smul_ei ht.1]
      linarith [ht.2]
    have h5 := hd h4
    rw [dist_eq_norm] at h5
    rw [neg_add_eq_sub]
    exact h5.le

/-- **The first order expansion of a boxed test function**, uniformly in the box. -/
theorem exists_tf_step (f : CcSmooth d) (i : Fin d) {ρ : ℝ}
    (hρ : ∀ x, ρ < ‖x‖ → f.toCc.1 x = 0 ∧ ∀ i, (dCc f i).1 x = 0) {η : ℝ} (hη : 0 < η) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ h₀ → ∀ (L : ℝ) [Fact (0 < L)], 2 * (ρ + 2) < L →
      ∀ y : Torus d L, ‖tf L f.toCc (y + cl L (h • ei i)) - tf L f.toCc y +
        (h : ℂ) • tf L (dCc f i) y‖ ≤ η * h := by
  set s := √(vb d (ρ + 1)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  obtain ⟨h₀, hh₀, H⟩ := exists_step f i (η := η / (s + 1)) (by positivity)
  refine ⟨min h₀ 1, lt_min hh₀ one_pos, fun h h0 hh L _ hL y => ?_⟩
  have hh1 : h ≤ 1 := hh.trans (min_le_right _ _)
  set v : Space d := h • ei i with hv
  have hvn : ‖v‖ = h := norm_smul_ei h0 i
  set η' := η / (s + 1) * h with hη'
  have hη0 : 0 ≤ η' := by positivity
  -- pointwise
  have pt : ∀ w : Torus d L, ‖f.toCc.1 (rep (w - cl L v)) - f.toCc.1 (rep w) +
      (h : ℂ) * (dCc f i).1 (rep w)‖ ≤ η' * ind d L (ρ + 1) w := by
    intro w
    rcases le_or_gt ‖rep w‖ (ρ + 1) with h1 | h1
    · have e1 : w - cl L v = cl L (rep w - v) := by
        conv_lhs => rw [← cl_rep w]
        funext l
        simp [cl]
      have e2 : rep (cl L (rep w - v)) = rep w - v := by
        refine rep_cl (mem_cube_of_norm_lt ?_)
        have := norm_sub_le (rep w) v
        linarith
      rw [e1, e2, ind_of_le h1, mul_one]
      exact H h h0 (hh.trans (min_le_left _ _)) (rep w)
    · have h2 : ρ < ‖rep w‖ := by linarith
      have h3 : ρ < ‖rep (w - cl L v)‖ := by
        have h4 := norm_rep_add_le (w - cl L v) (cl L v)
        rw [sub_add_cancel] at h4
        have h5 := norm_rep_cl_le (L := L) v
        linarith
      rw [(hρ _ h2).1, (hρ _ h2).2 i, (hρ _ h3).1, ind_of_lt h1]
      simp
  have hsq : ‖tf L f.toCc (y + cl L v) - tf L f.toCc y + (h : ℂ) • tf L (dCc f i) y‖ ^ 2 ≤
      (η' * s) ^ 2 := by
    rw [norm_sq_H1, mul_pow, hs, Real.sq_sqrt (vb_nonneg _ _)]
    have hb : BW fun x : Torus d L => η' ^ 2 * ib L (ρ + 1) y x := (bw_ib (ρ + 1) y).const_mul _
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hb.integrable ?_).trans
      ((integral_const_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (integral_ib_le (ρ + 1) y) (sq_nonneg _)))
    filter_upwards [Lp.coeFn_add (tf L f.toCc (y + cl L v) - tf L f.toCc y)
      ((h : ℂ) • tf L (dCc f i) y), Lp.coeFn_sub (tf L f.toCc (y + cl L v)) (tf L f.toCc y),
      Lp.coeFn_smul (h : ℂ) (tf L (dCc f i) y), tf_ae f.toCc (y + cl L v), tf_ae f.toCc y,
      tf_ae (dCc f i) y] with x k1 k2 k3 k4 k5 k6
    rw [k1, Pi.add_apply, k2, Pi.sub_apply, k3, Pi.smul_apply, k4, k5, k6, smul_eq_mul,
      ← sub_sub x y (cl L v)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (pt (x - y)) 2).trans (le_of_eq ?_)
    rw [mul_pow, sq (ind d L (ρ + 1) (x - y)), ← ib, ib_mul_self]
  refine (le_of_sq_le_sq hsq (by positivity)).trans ?_
  have : η / (s + 1) * h * s = η * h * (s / (s + 1)) := by ring
  rw [hη', this]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))

end NYMomentum.K

end
