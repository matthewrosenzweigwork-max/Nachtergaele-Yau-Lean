module

public import NYMomentum.Lib.L.Packet
public import NYMomentum.Lib.L.Slater

/-!
# The energy of separated packets (tex 2031-2036)

If distinct particles sit in disjoint balls of radius `ℓ/2`, each particle interacts with a bounded number
of others. So the interaction energy, and then the whole form, is at most a constant times the number of
particles.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.L

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ} {ι : Type*}

/-- The number of disjoint balls near a point. -/
theorem card_near {y : ι → Torus d L} {l : ℝ} (hl : 0 < l) (hL : l ≤ L)
    (hdis : Pairwise (Function.onFun Disjoint fun a => Metric.ball (y a) (l / 2))) {r : ℝ}
    (hr : 0 ≤ r) (x : Torus d L) (F : Finset ι) (hF : ∀ a ∈ F, dist (y a) x ≤ r) :
    (F.card : ℝ) ≤ ((4 * r + l) / l) ^ d := by
  have hsub (a : ι) : Metric.closedBall (y a) (l / 4) ⊆ Metric.ball (y a) (l / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  have h1 : volume (⋃ a ∈ F, Metric.closedBall (y a) (l / 4)) =
      ∑ a ∈ F, volume (Metric.closedBall (y a) (l / 4)) :=
    measure_biUnion_finset (fun a _ b _ hab => (hdis hab).mono (hsub a) (hsub b))
      fun a _ => Metric.isClosed_closedBall.measurableSet
  have h2 : (⋃ a ∈ F, Metric.closedBall (y a) (l / 4)) ⊆ Metric.closedBall x (r + l / 4) := by
    refine Set.iUnion₂_subset fun a ha => Metric.closedBall_subset_closedBall' ?_
    linarith [hF a ha]
  have h3 (a : ι) : volume (Metric.closedBall (y a) (l / 4)) = ENNReal.ofReal ((l / 2) ^ d) := by
    rw [volume_pi_closedBall _ (by positivity)]
    simp only [AddCircle.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (le_min (by linarith) (by positivity)), min_eq_right (by linarith)]
    congr 2; ring
  have h4 : volume (Metric.closedBall x (r + l / 4)) ≤ ENNReal.ofReal ((2 * (r + l / 4)) ^ d) := by
    rw [volume_pi_closedBall _ (by positivity)]
    simp only [AddCircle.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
    gcongr
    exact min_le_right _ _
  have h5 := (h1.symm.trans_le (measure_mono h2)).trans h4
  simp only [h3, Finset.sum_const, nsmul_eq_mul] at h5
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  rw [show (4 * r + l) / l = 2 * (r + l / 4) / (l / 2) by field_simp; ring, div_pow,
    le_div_iff₀ (by positivity)]
  exact h5

/-- The periodized interaction has the range and the size of `W`. -/
theorem periodic_bounds (W : Interaction d R) {MW : ℝ} (hMW : ∀ x, |W.toFun x| ≤ MW)
    (hL : 2 * R < L) (x : Torus d L) :
    |W.periodic L x| ≤ MW ∧ (W.periodic L x ≠ 0 → ‖x‖ ≤ |R|) := by
  rw [J.periodic_eq_rep W hL]
  refine ⟨hMW _, fun h => ?_⟩
  have h1 := W.support' (subset_tsupport _ h)
  rw [mem_closedBall_zero_iff] at h1
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun i =>
    (norm_apply_le_rep x i).trans (h1.trans (le_abs_self R))

/-- The number of neighbours. -/
def nbr (d : ℕ) (R l : ℝ) : ℝ := ((4 * (|R| + l / 2) + l) / l) ^ d

theorem nbr_nonneg {l : ℝ} (hl : 0 < l) : 0 ≤ nbr d R l := by unfold nbr; positivity

/-- The interaction energy of particles in distinct cells. -/
theorem symV_le (W : Interaction d R) {MW : ℝ} (hMW : ∀ x, |W.toFun x| ≤ MW) (hR : 2 * R < L)
    {y : ι → Torus d L} {l : ℝ} (hl : 0 < l) (hL : l ≤ L)
    (hdis : Pairwise (Function.onFun Disjoint fun a => Metric.ball (y a) (l / 2)))
    (m : Multipliers d L βs) {C₀ : ℝ} {X : Config d L n} (hm : ∀ j, |m.β (X j)| ≤ C₀)
    (c : Fin n → ι) (hc : Function.Injective c) (hX : ∀ i, X i ∈ Metric.ball (y (c i)) (l / 2)) :
    |C.symV W m X| ≤ |C₀| * MW * nbr d R l * n := by
  classical
  have hMW0 : 0 ≤ MW := (abs_nonneg _).trans (hMW 0)
  have h1 (i : Fin n) : ∑ j ∈ Finset.Ioi i,
      |(m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j)| ≤ |C₀| * MW * nbr d R l := by
    have h2 (j : Fin n) : |(m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j)| ≤
        if ‖X i - X j‖ ≤ |R| then |C₀| * MW else 0 := by
      obtain ⟨h3, h4⟩ := periodic_bounds W hMW hR (X i - X j)
      split_ifs with h
      · rw [abs_mul]
        refine mul_le_mul ?_ h3 (abs_nonneg _) (abs_nonneg _)
        have h5 := abs_add_le (m.β (X i)) (m.β (X j))
        rw [abs_div, abs_two]
        linarith [hm i, hm j, le_abs_self C₀]
      · rw [not_imp_comm.1 h4 h, mul_zero, abs_zero]
    refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.card_image_of_injective _ hc]
    refine card_near hl hL hdis (by positivity) (X i) _ fun a ha => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
    have h6 := (Finset.mem_filter.1 hj).2
    have h7 := hX j
    rw [Metric.mem_ball, dist_comm] at h7
    rw [← dist_eq_norm, dist_comm] at h6
    linarith [dist_triangle (y (c j)) (X j) (X i)]
  rw [C.symV]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (h1 i)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- An upper bound of the form with explicit constants. -/
theorem form_upper (W : Interaction d R) (m : Multipliers d L βs) {C₀ T K : ℝ} (hm : BddBy m C₀)
    {f : L2 d L n} (hf : ‖f‖ = 1) {D : Fin n → Fin d → L2 d L n}
    (hD : ∑ j, ∑ i, ‖D j i‖ ^ 2 ≤ T * n) (hV : ∀ᵐ X, f X ≠ 0 → |C.symV W m X| ≤ K * n) :
    (localForm W m f f D D).re ≤ (|C₀| * (T + d + 1) + K) * n := by
  rw [C.re_localForm_self]
  have h1 (j : Fin n) (i : Fin d) : (1 / 2 : ℝ) * (⟪D j i, C.mulOp (C.symB m j) (D j i)⟫_ℂ).re -
      (⟪f, C.mulOp (C.symX m j i) (D j i)⟫_ℂ).re ≤ |C₀| * (‖D j i‖ ^ 2 + 1) := by
    have a1 := (Complex.abs_re_le_norm _).trans
      (C.norm_inner_mulOp_le (C.symB_bound (n := n) m hm j) (D j i) (D j i))
    have a2 := (Complex.abs_re_le_norm _).trans
      (C.norm_inner_mulOp_le (C.symX_bound (n := n) m hm j i) f (D j i))
    rw [hf, one_mul] at a2
    have a3 := (abs_le.1 a1).2
    have a4 := (abs_le.1 a2).1
    have a5 := mul_nonneg (abs_nonneg C₀) (sq_nonneg (‖D j i‖ - 1))
    nlinarith [abs_nonneg C₀]
  have h2 (j : Fin n) : -(⟪f, C.mulOp (C.symZ m j) f⟫_ℂ).re ≤ |C₀| := by
    have := (Complex.abs_re_le_norm _).trans
      (C.norm_inner_mulOp_le (C.symZ_bound (n := n) m hm j) f f)
    rw [hf, one_mul, mul_one] at this
    linarith [(abs_le.1 this).1]
  have h3 : (⟪f, C.mulOp (C.symV W m) f⟫_ℂ).re ≤ K * n := by
    have b1 : ‖C.mulOp (C.symV W m) f‖ ≤ K * n * ‖f‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [C.coeFn_mulOp (C.bddMeas_symV W m) f, hV] with X h4 h5
      rw [h4, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases h6 : f X = 0
      · rw [h6, norm_zero, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (h5 h6) (norm_nonneg _)
    have b2 := (Complex.re_le_norm _).trans (norm_inner_le_norm f (C.mulOp (C.symV W m) f))
    rw [hf, mul_one] at b1
    rw [hf, one_mul] at b2
    exact b2.trans b1
  have s1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 j i
  have s2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_one] at s1 s2
  have s3 := mul_le_mul_of_nonneg_left hD (abs_nonneg C₀)
  linarith

end NYMomentum.L

end
