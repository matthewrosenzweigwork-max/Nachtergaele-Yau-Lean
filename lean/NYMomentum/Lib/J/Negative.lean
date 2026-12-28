module

public import NYMomentum.Defs.Decomposition
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Integral

/-!
# A decomposable interaction which takes a negative value

(2383-2389). `W₁` is the autocorrelation of an odd pair of bumps, which is negative at twice the
distance of the bumps from the origin; `W₀` is a bump near the origin.
-/

open MeasureTheory Filter Topology Matrix

public section

namespace NYMomentum.J

variable {d : ℕ}

/-- Autocorrelation of a continuous compactly supported function: it is positive definite. -/
theorem posSemidef_autocorrelation {g : Space d → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) (n : ℕ) (x : Fin n → Space d) :
    (Matrix.of fun i j => ∫ y, g y * g (y - (x i - x j))).PosSemidef := by
  have hsh : ∀ i, HasCompactSupport fun z => g (z - x i) := fun i =>
    hs.comp_homeomorph (Homeomorph.subRight (x i))
  have hc : ∀ i, Continuous fun z => g (z - x i) := fun i => hg.comp (continuous_sub_right _)
  have hi : ∀ i j, Integrable fun z => g (z - x i) * g (z - x j) := fun i j =>
    ((hc i).mul (hc j)).integrable_of_hasCompactSupport (hsh i).mul_right
  have hM : ∀ i j, (∫ y, g y * g (y - (x i - x j))) = ∫ z, g (z - x i) * g (z - x j) := by
    intro i j
    rw [← integral_sub_right_eq_self (fun y => g y * g (y - (x i - x j))) (x j)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have : z - x j - (x i - x j) = z - x i := by abel
    simp only [this, mul_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · refine IsHermitian.ext fun i j => ?_
    simp only [of_apply, star_trivial, hM]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  · have h : star v ⬝ᵥ ((Matrix.of fun i j => ∫ y, g y * g (y - (x i - x j))) *ᵥ v) =
        ∫ z, (∑ i, v i * g (z - x i)) ^ 2 := by
      simp only [dotProduct, mulVec, of_apply, star_trivial, hM, sq, Finset.sum_mul_sum]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [← integral_mul_const, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun z => by ring)
        · intro j _
          exact ((hi i j).const_mul (v i * v j)).congr (ae_of_all _ fun z => by ring)
      · intro i _
        refine integrable_finsetSum _ fun j _ => ?_
        exact ((hi i j).const_mul (v i * v j)).congr (ae_of_all _ fun z => by ring)
    rw [h]
    exact integral_nonneg fun z => sq_nonneg _

/-- (2383-2389): a decomposable interaction which is negative somewhere. -/
theorem decomposable_negative (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∃ W : Interaction d R, Nonempty (Decomposition W) ∧ ∃ x, W.toFun x < 0 := by
  let a : Space d := EuclideanSpace.single ⟨0, hd⟩ (R / 4)
  let φ : ContDiffBump (0 : Space d) := ⟨R / 16, R / 8, by positivity, by linarith⟩
  let g : Space d → ℝ := fun y => φ (y - a) - φ (y + a)
  let W₁ : Space d → ℝ := fun x => ∫ y, g y * g (y - x)
  have ha : ‖a‖ = R / 4 := by
    simp only [a, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have hφ0 : ∀ y : Space d, R / 8 ≤ ‖y‖ → φ y = 0 := fun y hy =>
    φ.zero_of_le_dist (by rwa [dist_zero_right])
  have hg : Continuous g :=
    (φ.continuous.comp (continuous_sub_right a)).sub (φ.continuous.comp (continuous_id.add continuous_const))
  have hg0 : ∀ y : Space d, 3 * R / 8 < ‖y‖ → g y = 0 := by
    intro y hy
    have h1 : R / 8 ≤ ‖y - a‖ := by
      have := norm_sub_norm_le y a
      linarith
    have h2 : R / 8 ≤ ‖y + a‖ := by
      have := norm_sub_norm_le y (-a)
      rw [norm_neg, sub_neg_eq_add] at this
      linarith
    simp [g, hφ0 _ h1, hφ0 _ h2]
  have hgs : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Space d) (3 * R / 8)) fun y hy =>
      hg0 y (by simpa using hy)
  have hW₁c : Continuous W₁ := by
    have h : W₁ = fun x => ∫ y in Metric.closedBall (0 : Space d) (3 * R / 8), g y * g (y - x) := by
      funext x
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      rw [hg0 y (by simpa using hy), zero_mul]
    rw [h]
    refine continuous_parametric_integral_of_continuous ?_ (isCompact_closedBall _ _)
    exact (hg.comp continuous_snd).mul (hg.comp (continuous_snd.sub continuous_fst))
  have hW₁e : ∀ x, W₁ (-x) = W₁ x := by
    intro x
    simp only [W₁, sub_neg_eq_add]
    rw [← integral_sub_right_eq_self (fun y => g y * g (y + x)) x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [sub_add_cancel, mul_comm]
  have hW₁0 : ∀ x : Space d, 3 * R / 4 < ‖x‖ → W₁ x = 0 := by
    intro x hx
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    rcases lt_or_ge (3 * R / 8) ‖y‖ with hy | hy
    · simp [hg0 y hy]
    · have h : 3 * R / 8 < ‖y - x‖ := by
        have := norm_sub_norm_le x y
        rw [norm_sub_rev] at this
        linarith
      simp [hg0 _ h]
  refine ⟨⟨fun x => φ x + W₁ x, φ.continuous.add hW₁c, fun x => by rw [φ.neg, hW₁e], ?_⟩,
    ⟨⟨φ, W₁, fun _ => rfl, fun _ => φ.nonneg, ?_, posSemidef_autocorrelation hg hgs⟩⟩,
    a + a, ?_⟩
  · refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra h
    rw [not_le] at h
    exact hx (by
      change φ x + W₁ x = 0
      rw [hφ0 x (by linarith), hW₁0 x (by linarith), add_zero])
  · rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
    exact one_pos
  · have haa : ‖a + a‖ = R / 2 := by
      rw [← two_smul ℝ a, norm_smul, ha]
      norm_num
      ring
    have hsep : ∀ y u v : Space d, R / 4 ≤ ‖u - v‖ → φ (y - u) * φ (y - v) = 0 := by
      intro y u v huv
      rcases lt_or_ge ‖y - u‖ (R / 8) with h | h
      · have h' : R / 8 ≤ ‖y - v‖ := by
          have h1 := norm_sub_le (y - v) (y - u)
          rw [sub_sub_sub_cancel_left] at h1
          linarith
        rw [hφ0 _ h', mul_zero]
      · rw [hφ0 _ h, zero_mul]
    have hprod : ∀ y, g y * g (y - (a + a)) = -(φ (y - a)) ^ 2 := by
      intro y
      have h1 : y - (a + a) - a = y - (a + a + a) := by abel
      have h2 : y - (a + a) + a = y - a := by abel
      have h3 : y + a = y - -a := by abel
      have e1 : φ (y - a) * φ (y - (a + a + a)) = 0 := hsep _ _ _ (by
        have : a - (a + a + a) = -(a + a) := by abel
        rw [this, norm_neg, haa]
        linarith)
      have e2 : φ (y - -a) * φ (y - (a + a + a)) = 0 := hsep _ _ _ (by
        have : -a - (a + a + a) = -((a + a) + (a + a)) := by abel
        rw [this, norm_neg, ← two_smul ℝ (a + a), norm_smul, haa]
        norm_num
        linarith)
      have e3 : φ (y - -a) * φ (y - a) = 0 := hsep _ _ _ (by
        have : -a - a = -(a + a) := by abel
        rw [this, norm_neg, haa]
        linarith)
      simp only [g, h1, h2, h3]
      linear_combination e1 - e2 + e3
    have hneg : W₁ (a + a) < 0 := by
      have h : W₁ (a + a) = -∫ y, (φ y) ^ 2 := by
        simp only [W₁, hprod, integral_neg]
        rw [integral_sub_right_eq_self (fun y => φ y ^ 2) a]
      rw [h, neg_lt_zero]
      refine (φ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
        (φ.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
        (fun _ => sq_nonneg _) ?_
      rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
      norm_num
    change φ (a + a) + W₁ (a + a) < 0
    rw [hφ0 _ (by rw [haa]; linarith), zero_add]
    exact hneg

end NYMomentum.J

end
