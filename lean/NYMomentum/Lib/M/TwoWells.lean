module

public import NYMomentum.Lib.M.PacketEnergy
public import NYMomentum.Defs.MultipliersScale

/-!
# Two cubes with attractive interaction (2380-2400)

Geometry of the trial state for the discontinuous inverse temperature: cubes `Q_±` of side `s` centred
at `±z/2`, on which `W_L(x - y) ≤ -κ`, and grids of packets in them.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {d : ℕ} {R : ℝ}

/-- The data of the two cubes: `W ≤ -κ` in the cube of side `2 s` around `z`, inside the range. -/
@[expose] def Wells (W : Interaction d R) (z : Space d) (i : Fin d) (s κ M : ℝ) : Prop :=
  0 < s ∧ 0 < κ ∧ 0 ≤ M ∧ s < z.ofLp i ∧ (∀ k, |z.ofLp k| + s < R) ∧
    (∀ w : Space d, (∀ k, |w.ofLp k - z.ofLp k| ≤ s) → W.toFun w ≤ -κ) ∧ ∀ w, |W.toFun w| ≤ M

section Projections

variable {W : Interaction d R} {z : Space d} {i : Fin d} {s κ M : ℝ}

theorem Wells.s_pos (h : Wells W z i s κ M) : 0 < s := h.1
theorem Wells.κ_pos (h : Wells W z i s κ M) : 0 < κ := h.2.1
theorem Wells.M_nonneg (h : Wells W z i s κ M) : 0 ≤ M := h.2.2.1
theorem Wells.s_lt (h : Wells W z i s κ M) : s < z.ofLp i := h.2.2.2.1
theorem Wells.range (h : Wells W z i s κ M) (k : Fin d) : |z.ofLp k| + s < R := h.2.2.2.2.1 k
theorem Wells.attr (h : Wells W z i s κ M) (w : Space d)
    (hw : ∀ k, |w.ofLp k - z.ofLp k| ≤ s) : W.toFun w ≤ -κ := h.2.2.2.2.2.1 w hw
theorem Wells.bound (h : Wells W z i s κ M) (w : Space d) : |W.toFun w| ≤ M := h.2.2.2.2.2.2 w

end Projections

/-- If `W` takes a negative value, such cubes exist. -/
theorem exists_wells (hd : 1 ≤ d) (W : Interaction d R) (hneg : ∃ x, W.toFun x < 0) :
    ∃ z i s κ M, Wells W z i s κ M := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Space d) := inferInstance
  have hopen : IsOpen {x : Space d | W.toFun x < 0} := isOpen_lt W.continuous' continuous_const
  obtain ⟨z₀, hz₀, hz₀n⟩ := (dense_compl_singleton (0 : Space d)).exists_mem_open hopen hneg
  obtain ⟨z, i, hzneg, hzi⟩ : ∃ z : Space d, ∃ i, W.toFun z < 0 ∧ 0 < z.ofLp i := by
    obtain ⟨i, hi⟩ : ∃ i, z₀.ofLp i ≠ 0 := by
      by_contra! h
      exact hz₀ (PiLp.ext h)
    rcases lt_or_gt_of_ne hi with h | h
    · refine ⟨-z₀, i, ?_, ?_⟩
      · rw [W.even']; exact hz₀n
      · rw [PiLp.neg_apply]; linarith
    · exact ⟨z₀, i, hz₀n, h⟩
  have hsub : {x : Space d | W.toFun x < 0} ⊆ Metric.closedBall 0 R := fun x hx =>
    W.support' (subset_tsupport _ (ne_of_lt hx))
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 fun h => by rw [h] at hzi; exact lt_irrefl _ hzi
  have hzR : ‖z‖ < R := by
    have h1 : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hsub hzneg)
    have h2 := interior_maximal hsub hopen hzneg
    rw [interior_closedBall _ (by linarith)] at h2
    exact mem_ball_zero_iff.1 h2
  obtain ⟨M, hM⟩ := (A.hasCompactSupport_interaction W).exists_bound_of_continuous W.continuous'
  have hc : Continuous fun y : Fin d → ℝ => W.toFun (WithLp.toLp 2 y) :=
    W.continuous'.comp (PiLp.continuous_toLp 2 _)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hc z.ofLp (-(W.toFun z) / 2) (by linarith)
  set s := min (δ / 2) (min (z.ofLp i / 2) ((R - ‖z‖) / 2)) with hs
  have hs0 : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have h1 : s ≤ δ / 2 := min_le_left _ _
  have h2 : s ≤ z.ofLp i / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : s ≤ (R - ‖z‖) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨z, i, s, -(W.toFun z) / 2, M, hs0, by linarith, (norm_nonneg _).trans (hM 0),
    by linarith, fun k => ?_, fun w hw => ?_, hM⟩
  · have h4 := PiLp.norm_apply_le z k
    rw [Real.norm_eq_abs] at h4
    linarith
  · have h4 : dist w.ofLp z.ofLp < δ := by
      refine lt_of_le_of_lt ((dist_pi_le_iff hs0.le).2 fun k => ?_) (by linarith)
      rw [Real.dist_eq]; exact hw k
    have h5 := hball _ h4
    rw [Real.dist_eq] at h5
    have h6 := (abs_lt.1 h5).2
    change W.toFun w - W.toFun z < _ at h6
    linarith

variable {L : ℝ} [Fact (0 < L)]

/-- `x` has a representative in the cube of side `s` around `w`. -/
@[expose] def Loc (L : ℝ) (s : ℝ) (w : Space d) (x : Torus d L) : Prop :=
  ∃ y : Space d, I.cov d L y = x ∧ ∀ k, |y.ofLp k - w.ofLp k| ≤ s / 2

section Wells

variable {W : Interaction d R} {z : Space d} {i : Fin d} {s κ M : ℝ}

/-- A point near `Q_±` is given by its representative. -/
theorem Wells.rep_eq (h : Wells W z i s κ M) (hL : 2 * R < L) {ε : ℝ} (hε : |ε| = 1)
    {y : Space d} (hy : ∀ k, |y.ofLp k - ((ε / 2) • z).ofLp k| ≤ s / 2) :
    rep (I.cov d L y) = y := by
  refine I.rep_cov fun k => ?_
  have h1 := hy k
  have h2 := h.range k
  have h3 : |((ε / 2) • z).ofLp k| = |z.ofLp k| / 2 := by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_div, hε]; norm_num; ring
  have h4 := abs_sub_abs_le_abs_sub (y.ofLp k) (((ε / 2) • z).ofLp k)
  have h5 : |y.ofLp k| < L / 2 := by linarith [abs_nonneg (z.ofLp k), (Fact.out : 0 < L)]
  rw [abs_lt] at h5
  exact ⟨by linarith, by linarith⟩

theorem Wells.sign_neg (h : Wells W z i s κ M) (hL : 2 * R < L) {x : Torus d L}
    (hx : Loc L s ((-1 / 2 : ℝ) • z) x) : (rep x).ofLp i < 0 := by
  obtain ⟨y, rfl, hy⟩ := hx
  rw [h.rep_eq hL (by norm_num) hy]
  have h1 := (abs_le.1 (hy i)).2
  rw [PiLp.smul_apply, smul_eq_mul] at h1
  linarith [h.s_lt]

theorem Wells.sign_pos (h : Wells W z i s κ M) (hL : 2 * R < L) {x : Torus d L}
    (hx : Loc L s ((1 / 2 : ℝ) • z) x) : 0 < (rep x).ofLp i := by
  obtain ⟨y, rfl, hy⟩ := hx
  rw [h.rep_eq hL (by norm_num) hy]
  have h1 := (abs_le.1 (hy i)).1
  rw [PiLp.smul_apply, smul_eq_mul] at h1
  linarith [h.s_lt]

/-- The interaction between the two cubes. -/
theorem Wells.attr_periodic (h : Wells W z i s κ M) (hL : 2 * R < L) {x x' : Torus d L}
    (hx : Loc L s ((-1 / 2 : ℝ) • z) x) (hx' : Loc L s ((1 / 2 : ℝ) • z) x') :
    W.periodic L (x' - x) ≤ -κ := by
  obtain ⟨y, rfl, hy⟩ := hx
  obtain ⟨y', rfl, hy'⟩ := hx'
  have h0 (k : Fin d) : |(y' - y).ofLp k - z.ofLp k| ≤ s := by
    have h1 := abs_le.1 (hy k)
    have h2 := abs_le.1 (hy' k)
    rw [PiLp.smul_apply, smul_eq_mul] at h1 h2
    rw [PiLp.sub_apply, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h3 : I.cov d L y' - I.cov d L y = I.cov d L (y' - y) := by
    funext k
    simp [I.cov]
  rw [h3, periodic_cov_eq W fun k => ?_]
  · exact h.attr _ h0
  · have h4 := abs_sub_abs_le_abs_sub ((y' - y).ofLp k) (z.ofLp k)
    linarith [h0 k, h.range k]

theorem Wells.bound_periodic (h : Wells W z i s κ M) (hL : 2 * R < L) (x : Torus d L) :
    W.periodic L x ≤ M := by
  rw [J.periodic_eq_rep W hL]
  exact (le_abs_self _).trans (h.bound _)

end Wells

/-- The centres of a `k × k` grid in the cube of side `s` around `w`, in two coordinate directions. -/
@[expose] noncomputable def ctr (s : ℝ) (i₀ i₁ : Fin d) (w : Space d) (k : ℕ) (a : Fin k × Fin k) :
    Space d :=
  w + EuclideanSpace.single i₀ (s * (((a.1 : ℕ) + 1 / 2) / k - 1 / 2)) +
    EuclideanSpace.single i₁ (s * (((a.2 : ℕ) + 1 / 2) / k - 1 / 2))

theorem ctr_apply (s : ℝ) {i₀ i₁ : Fin d} (h01 : i₀ ≠ i₁) (w : Space d) (k : ℕ)
    (a : Fin k × Fin k) (j : Fin d) : (ctr s i₀ i₁ w k a).ofLp j = w.ofLp j +
      if j = i₀ then s * (((a.1 : ℕ) + 1 / 2) / k - 1 / 2) else
        if j = i₁ then s * (((a.2 : ℕ) + 1 / 2) / k - 1 / 2) else 0 := by
  rw [ctr, PiLp.add_apply, PiLp.add_apply, add_assoc]
  congr 1
  by_cases h0 : j = i₀
  · subst h0
    simp [h01]
  · by_cases h1 : j = i₁
    · subst h1
      simp [h0]
    · simp [h0, h1]

theorem grid_abs_le {s : ℝ} (hs : 0 < s) {k : ℕ} (a : Fin k) :
    |s * (((a : ℕ) + 1 / 2) / k - 1 / 2)| ≤ s / 2 - s / k / 2 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast a.pos
  have h1 : ((a : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast a.2
  have h2 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
  have e1 : s * (((a : ℕ) + 1 / 2) / k - 1 / 2) = s / k * (((a : ℕ) + 1 / 2) - k / 2) := by
    field_simp
  have e2 : s / 2 - s / k / 2 = s / k * (k / 2 - 1 / 2) := by field_simp
  have h3 : 0 < s / k := by positivity
  rw [e1, e2, abs_mul, abs_of_pos h3]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) h3.le <;> linarith

/-- A packet of the grid lies in the cube. -/
theorem loc_of_near {s : ℝ} (hs : 0 < s) {i₀ i₁ : Fin d} (h01 : i₀ ≠ i₁) (w : Space d) {k : ℕ}
    (a : Fin k × Fin k) {x : Torus d L}
    (hx : ‖rep (x - I.cov d L (ctr s i₀ i₁ w k a))‖ ≤ s / k / 4) :
    ∃ y : Space d, I.cov d L y = x ∧ (∀ j, |y.ofLp j - w.ofLp j| ≤ s / 2) ∧
      ∀ j, |y.ofLp j - (ctr s i₀ i₁ w k a).ofLp j| ≤ s / k / 4 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast a.1.pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast a.1.pos
  set r := rep (x - I.cov d L (ctr s i₀ i₁ w k a)) with hr
  have h1 (j : Fin d) : |r.ofLp j| ≤ s / k / 4 := by
    have := (PiLp.norm_apply_le r j).trans hx
    rwa [Real.norm_eq_abs] at this
  have h3 : 0 < s / k := by positivity
  have h4 : s / k ≤ s := div_le_self hs.le hk1
  refine ⟨ctr s i₀ i₁ w k a + r, ?_, fun j => ?_, fun j => ?_⟩
  · have h2 : I.cov d L (ctr s i₀ i₁ w k a + r) = I.cov d L (ctr s i₀ i₁ w k a) + I.cov d L r := by
      funext j; simp [I.cov]
    rw [h2, hr, I.cov_rep]; abel
  · rw [PiLp.add_apply, ctr_apply s h01]
    have h5 : |if j = i₀ then s * (((a.1 : ℕ) + 1 / 2) / k - 1 / 2) else
        if j = i₁ then s * (((a.2 : ℕ) + 1 / 2) / k - 1 / 2) else 0| ≤ s / 2 - s / k / 2 := by
      split_ifs
      · exact grid_abs_le hs a.1
      · exact grid_abs_le hs a.2
      · rw [abs_zero]; linarith
    rw [abs_le] at h5 ⊢
    have h6 := abs_le.1 (h1 j)
    constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
  · rw [PiLp.add_apply, add_sub_cancel_left]; exact h1 j

/-- Different grid points are at distance at least the side of a cell in some coordinate. -/
theorem ctr_sep {s : ℝ} (hs : 0 < s) {i₀ i₁ : Fin d} (h01 : i₀ ≠ i₁) (w : Space d) {k : ℕ}
    {a b : Fin k × Fin k} (hab : a ≠ b) :
    ∃ j, s / k ≤ |(ctr s i₀ i₁ w k a).ofLp j - (ctr s i₀ i₁ w k b).ofLp j| := by
  have hk : (0 : ℝ) < k := by exact_mod_cast a.1.pos
  have key (a b : Fin k) (h : a ≠ b) :
      s / k ≤ |s * (((a : ℕ) + 1 / 2) / k - 1 / 2) - s * (((b : ℕ) + 1 / 2) / k - 1 / 2)| := by
    have e : s * (((a : ℕ) + 1 / 2) / k - 1 / 2) - s * (((b : ℕ) + 1 / 2) / k - 1 / 2) =
        s / k * (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) := by field_simp; ring
    have h1 : (1 : ℝ) ≤ |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| := by
      have h2 : ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) ≠ 0 := by
        intro h3; exact h (Fin.ext (by omega))
      exact_mod_cast Int.one_le_abs h2
    have h3 : 0 < s / k := by positivity
    rw [e, abs_mul, abs_of_pos h3]
    exact le_mul_of_one_le_right h3.le h1
  by_cases h1 : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := fun h => hab (Prod.ext h1 h)
    refine ⟨i₁, (key _ _ h2).trans_eq ?_⟩
    rw [ctr_apply s h01, ctr_apply s h01]
    simp [h01.symm]
  · refine ⟨i₀, (key _ _ h1).trans_eq ?_⟩
    rw [ctr_apply s h01, ctr_apply s h01]
    simp

end NYMomentum.M

end
