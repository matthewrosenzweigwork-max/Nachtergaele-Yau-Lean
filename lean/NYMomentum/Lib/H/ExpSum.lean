module

public import NYMomentum.Defs.ExpGrowth
public import NYMomentum.Defs.RealPt
public import NYMomentum.Lib.D.RealPoints

/-!
# Exponential sums of bounded frequency

Finite sums `∑ c_l e^{λ_l(z)}` on `ℂ^D`, whose exponents are imaginary on `ℝ^D` and of size at most
`Q`, with `∑ |c_l| ≤ A`: growth in the complex domain, bound of the real gradient, products and sums.
-/

open MeasureTheory Filter Topology

public section

namespace NYMomentum.H

variable {N : ℕ}

/-- The size of the imaginary part. -/
@[expose] def imn (z : EuclideanSpace ℂ (Fin N)) : ℝ := ∑ a, |(z a).im|

theorem imn_nonneg (z : EuclideanSpace ℂ (Fin N)) : 0 ≤ imn z :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem continuous_imn : Continuous (imn : EuclideanSpace ℂ (Fin N) → ℝ) := by
  unfold imn; fun_prop

/-- Exponential sums with frequencies at most `Q` and coefficient sum at most `A`. -/
@[expose] def ExpSum (Q A : ℝ) (B : EuclideanSpace ℂ (Fin N) → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (q : ι → EuclideanSpace ℂ (Fin N) →L[ℂ] ℂ),
    (∀ l z, (q l z).re ≤ Q * imn z) ∧ (∀ l y, ‖q l (realPt y)‖ ≤ Q * ‖y‖) ∧
    ∑ l, ‖c l‖ ≤ A ∧ ∀ z, B z = ∑ l, c l * Complex.exp (q l z)

variable {Q Q' A A' : ℝ} {B B' : EuclideanSpace ℂ (Fin N) → ℂ}

theorem ExpSum.nonneg (h : ExpSum Q A B) : 0 ≤ A := by
  obtain ⟨ι, _, c, q, -, -, h3, -⟩ := h
  exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans h3

theorem ExpSum.mul (h : ExpSum Q A B) (h' : ExpSum Q' A' B') :
    ExpSum (Q + Q') (A * A') fun z => B z * B' z := by
  have hA := h.nonneg
  obtain ⟨ι, _, c, q, h1, h2, h3, h4⟩ := h
  obtain ⟨ι', _, c', q', h1', h2', h3', h4'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun l => c l.1 * c' l.2, fun l => q l.1 + q' l.2, fun l z => ?_,
    fun l y => ?_, ?_, fun z => ?_⟩
  · change (q l.1 z + q' l.2 z).re ≤ _
    rw [Complex.add_re, add_mul]
    exact add_le_add (h1 _ _) (h1' _ _)
  · change ‖q l.1 (realPt y) + q' l.2 (realPt y)‖ ≤ _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h2 _ _) (h2' _ _))
  · simp only [norm_mul]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    exact mul_le_mul h3 h3' (Finset.sum_nonneg fun _ _ => norm_nonneg _) hA
  · dsimp only
    rw [h4, h4', Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change _ = c i * c' j * Complex.exp (q i z + q' j z)
    rw [Complex.exp_add]
    ring

theorem ExpSum.add (h : ExpSum Q A B) (h' : ExpSum Q A' B') :
    ExpSum Q (A + A') fun z => B z + B' z := by
  obtain ⟨ι, _, c, q, h1, h2, h3, h4⟩ := h
  obtain ⟨ι', _, c', q', h1', h2', h3', h4'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim q q', ?_, ?_, ?_, fun z => ?_⟩
  · rintro (l | l) z
    exacts [h1 l z, h1' l z]
  · rintro (l | l) y
    exacts [h2 l y, h2' l y]
  · rw [Fintype.sum_sum_type]
    exact add_le_add h3 h3'
  · dsimp only
    rw [h4, h4', Fintype.sum_sum_type]
    rfl

theorem ExpSum.neg (h : ExpSum Q A B) : ExpSum Q A fun z => -B z := by
  obtain ⟨ι, _, c, q, h1, h2, h3, h4⟩ := h
  refine ⟨ι, inferInstance, fun l => -c l, q, h1, h2, by simpa using h3, fun z => ?_⟩
  dsimp only
  rw [h4, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => (neg_mul _ _).symm

theorem ExpSum.sub (h : ExpSum Q A B) (h' : ExpSum Q A' B') :
    ExpSum Q (A + A') fun z => B z - B' z := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem ExpSum.differentiable (h : ExpSum Q A B) : Differentiable ℂ B := by
  obtain ⟨ι, _, c, q, -, -, -, h4⟩ := h
  rw [funext h4]
  fun_prop

theorem ExpSum.norm_le (h : ExpSum Q A B) (z : EuclideanSpace ℂ (Fin N)) :
    ‖B z‖ ≤ A * Real.exp (Q * imn z) := by
  obtain ⟨ι, _, c, q, h1, -, h3, h4⟩ := h
  rw [h4]
  calc _ ≤ ∑ l, ‖c l‖ * Real.exp (Q * imn z) := by
        refine norm_sum_le_of_le _ fun l _ => ?_
        rw [norm_mul, Complex.norm_exp]
        gcongr
        exact h1 l z
    _ = (∑ l, ‖c l‖) * Real.exp (Q * imn z) := by rw [Finset.sum_mul]
    _ ≤ _ := by gcongr

theorem imn_realPt (y : EuclideanSpace ℝ (Fin N)) : imn (realPt y) = 0 := by
  simp [imn]

theorem ExpSum.norm_realPt_le (h : ExpSum Q A B) (y : EuclideanSpace ℝ (Fin N)) :
    ‖B (realPt y)‖ ≤ A := by
  have h1 := h.norm_le (realPt y)
  rwa [imn_realPt, mul_zero, Real.exp_zero, mul_one] at h1

/-- The real restriction is Lipschitz. -/
theorem ExpSum.norm_sub_le (h : ExpSum Q A B) (hQ : 0 ≤ Q) (y y' : EuclideanSpace ℝ (Fin N)) :
    ‖B (realPt y) - B (realPt y')‖ ≤ A * Q * ‖y - y'‖ := by
  obtain ⟨ι, _, c, q, h1, h2, h3, h4⟩ := h
  have hre (l : ι) (y : EuclideanSpace ℝ (Fin N)) : (q l (realPt y)).re = 0 := by
    have hneg : realPt (-y) = -realPt y := by
      have := D.realPt_smul (-1) y
      simpa using this
    have h5 := h1 l (realPt y)
    have h6 := h1 l (realPt (-y))
    rw [hneg, map_neg, Complex.neg_re, ← hneg, imn_realPt] at h6
    rw [imn_realPt] at h5
    linarith
  have hsub : realPt y - realPt y' = realPt (y - y') := by
    rw [sub_eq_iff_eq_add, ← D.realPt_add, sub_add_cancel]
  have hexp (l : ι) (y : EuclideanSpace ℝ (Fin N)) :
      q l (realPt y) = Complex.I * ((q l (realPt y)).im : ℂ) := by
    apply Complex.ext <;> simp [hre]
  have key (l : ι) : ‖Complex.exp (q l (realPt y)) - Complex.exp (q l (realPt y'))‖ ≤
      Q * ‖y - y'‖ := by
    have e : Complex.exp (q l (realPt y)) - Complex.exp (q l (realPt y')) =
        Complex.exp (q l (realPt y')) * (Complex.exp (Complex.I *
          ((q l (realPt (y - y'))).im : ℂ)) - 1) := by
      rw [← hexp, ← hsub, map_sub, mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one]
    rw [e, norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    exact (Complex.abs_im_le_norm _).trans (h2 l _)
  rw [h4, h4, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ l, ‖c l‖ * (Q * ‖y - y'‖) := by
        refine norm_sum_le_of_le _ fun l _ => ?_
        rw [← mul_sub, norm_mul]
        gcongr
        exact key l
    _ = (∑ l, ‖c l‖) * (Q * ‖y - y'‖) := by rw [Finset.sum_mul]
    _ ≤ A * (Q * ‖y - y'‖) := by gcongr
    _ = _ := by ring

theorem ExpSum.norm_fderiv_le (h : ExpSum Q A B) (hQ : 0 ≤ Q) (y : EuclideanSpace ℝ (Fin N)) :
    ‖fderiv ℝ (fun y => B (realPt y)) y‖ ≤ A * Q := by
  have hA := h.nonneg
  have hL : LipschitzWith (A * Q).toNNReal fun y => B (realPt y) :=
    LipschitzWith.of_dist_le_mul fun y y' => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hA hQ)]
      exact h.norm_sub_le hQ y y'
  have h1 := norm_fderiv_le_of_lipschitz ℝ hL (x₀ := y)
  rwa [Real.coe_toNNReal _ (mul_nonneg hA hQ)] at h1

/-- Uniform growth of a family of exponential sums of frequency `O(M)` and polynomial size. -/
theorem exists_expGrowth (τ : ℝ) {q₀ : ℝ} (hq : 0 ≤ q₀) (C : ℝ) (hC : 0 ≤ C) :
    ∃ G : Set (EuclideanSpace ℂ (Fin N)) → ℝ, ∀ (M : ℝ) (B : EuclideanSpace ℂ (Fin N) → ℂ),
      0 ≤ M → ExpSum (q₀ * M) (C * Real.exp M) B → ExpGrowth τ G M B := by
  classical
  have hK (K : Set (EuclideanSpace ℂ (Fin N))) : ∃ b : ℝ, 0 ≤ b ∧ (IsCompact K → ∀ z ∈ K, imn z ≤ b) := by
    by_cases hK : IsCompact K
    · obtain ⟨b, hb⟩ := hK.bddAbove_image continuous_imn.continuousOn
      exact ⟨max b 0, le_max_right _ _, fun _ z hz =>
        (hb (Set.mem_image_of_mem _ hz)).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hK⟩
  choose b hb0 hb using hK
  refine ⟨fun K => C + 1 + q₀ * b K, fun M B hM h => ⟨h.differentiable.differentiableOn,
    fun K _ hKc z hz => ?_⟩⟩
  have h0 : 0 ≤ q₀ * b K := mul_nonneg hq (hb0 K)
  calc ‖B z‖ ≤ C * Real.exp M * Real.exp (q₀ * M * imn z) := h.norm_le z
    _ ≤ C * Real.exp M * Real.exp (q₀ * M * b K) := by
        gcongr; exact hb K hKc z hz
    _ = C * Real.exp ((1 + q₀ * b K) * M) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (C + 1 + q₀ * b K) * Real.exp ((C + 1 + q₀ * b K) * M) := by
        gcongr <;> linarith

end NYMomentum.H

end
