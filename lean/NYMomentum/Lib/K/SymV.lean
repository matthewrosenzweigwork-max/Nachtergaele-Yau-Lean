module

public import NYMomentum.Defs.MultipliersVariation
public import NYMomentum.Lib.C.FormOps
public import NYMomentum.Lib.J.Pairs
public import NYMomentum.Lib.K.PairCount
public import NYMomentum.Lib.K.PeriodicPos
public import NYMomentum.Lib.K.Split

/-!
# Lower bound of the weighted interaction

(2128-2176): for almost every configuration the weighted interaction `∑_{i<j} U_β` dominates a
multiple of the number of close pairs minus a multiple of the number of particles, uniformly in the
volume, if the variation of `√β` at distance `R` is small or if `W ≥ 0`.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

public section

namespace NYMomentum.K

open C J

variable {d : ℕ} {R : ℝ}

/-- An interaction is bounded. -/
theorem exists_interaction_bound (W : Interaction d R) : ∃ M, 0 ≤ M ∧ ∀ x, |W.toFun x| ≤ M := by
  obtain ⟨M, hM⟩ :=
    W.continuous'.bounded_above_of_compact_support (A.hasCompactSupport_interaction W)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- An interaction vanishes outside its range. -/
theorem interaction_eq_zero (W : Interaction d R) {x : Space d} (hx : R < ‖x‖) : W.toFun x = 0 := by
  by_contra h
  have := W.support' (subset_tsupport _ h)
  rw [mem_closedBall_zero_iff] at this
  exact absurd this (not_le.2 hx)

section
variable {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs : ℝ}

/-- Two different particles are distributed absolutely continuously. -/
theorem quasiMeasurePreserving_pair {i j : Fin n} (hij : i ≠ j) :
    QuasiMeasurePreserving (fun X : Config d L n => (X i, X j)) volume
      (volume.prod volume) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Torus d L) i)
    have h2 := Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure (Torus d L))) k
    have h3 : QuasiMeasurePreserving (Prod.map id (Function.eval k))
        ((volume : Measure (Torus d L)).prod (volume : Measure (Config d L n)))
        (volume.prod volume) :=
      (QuasiMeasurePreserving.id _).prodMap h2
    exact h3.comp h1.quasiMeasurePreserving

/-- Small variation of `√β` at almost every configuration. -/
theorem ae_variation_lt (m : Multipliers d L βs) {ε : ℝ}
    (h : m.variation R < ENNReal.ofReal ε) :
    ∀ᵐ X : Config d L n, ∀ i j, i ≠ j → ‖rep (X i - X j)‖ ≤ R →
      |√(m.β (X i)) - √(m.β (X j))| ≤ ε := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun X h => absurd hij h
  have h1 := ae_lt_of_essSup_lt h
  filter_upwards [(quasiMeasurePreserving_pair hij).ae h1] with X hX _ hR
  rw [ite_eq_left hR] at hX
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).1 hX).le

/-- The number of ordered pairs in the core is controlled by `Θ`. -/
theorem sum_ind_le (θ : Interaction d R) (hL : 2 * R < L) {r : ℝ}
    (h0 : ∀ x, 0 ≤ θ.toFun x) (h1 : ∀ x, ‖x‖ ≤ r → θ.toFun x = 1) (X : Config d L n) :
    ∑ i, ∑ j, ind d L r (X i - X j) ≤ n + 2 * pairPotential θ X := by
  have h := two_mul_sum_Ioi (fun i j => ind d L r (X i - X j)) fun i j => ind_sub_comm r _ _
  have h2 : ∑ i, ind d L r (X i - X i) ≤ n := by
    refine (Finset.sum_le_sum fun i _ => ind_le_one r (X i - X i)).trans ?_
    simp
  have h3 : ∑ i, ∑ j ∈ Ioi i, ind d L r (X i - X j) ≤ pairPotential θ X := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [periodic_eq_rep θ hL]
    rcases le_or_gt ‖rep (X i - X j)‖ r with h4 | h4
    · rw [ind_of_le h4, h1 _ h4]
    · rw [ind_of_lt h4]; exact h0 _
  linarith

/-- (2128-2150): the deterministic lower bound. -/
theorem weighted_lower {W θ W' : Interaction d R} (hL : 2 * R < L) {a M M' ε C₀ : ℝ} (ha : 0 ≤ a)
    (hβ : 0 ≤ βs) (h0 : ∀ x, 0 ≤ θ.toFun x) (hs : ∀ x, W.toFun x = W'.toFun x + a * θ.toFun x)
    (hpos : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → Space d), (∀ i, 0 ≤ s i) →
      0 ≤ ∑ i, ∑ j, s i * s j * W'.toFun (x i - x j))
    (hM : ∀ x, |W.toFun x| ≤ M) (hM' : |W'.toFun 0| ≤ M') (X : Config d L n) (b : Fin n → ℝ)
    (hb : ∀ i, βs ≤ b i) (hb' : ∀ i, b i ≤ C₀)
    (hv : ∀ i j, i ≠ j → ‖rep (X i - X j)‖ ≤ R → |√(b i) - √(b j)| ≤ ε) :
    a * βs * pairPotential θ X - M' * C₀ / 2 * n
        - M * ε ^ 2 / 2 * ∑ i, ∑ j, ind d L R (X i - X j) ≤
      ∑ i, ∑ j ∈ Ioi i, (b i + b j) / 2 * W.periodic L (X i - X j) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hb0 : ∀ i, 0 ≤ b i := fun i => hβ.trans (hb i)
  -- positivity of the regular part
  have h1 := periodic_nonneg (L := L) W' hpos (fun i => √(b i)) (fun i => Real.sqrt_nonneg _) X
  have h2 := two_mul_sum_Ioi (fun i j => √(b i) * √(b j) * W'.periodic L (X i - X j)) fun i j => by
    rw [← neg_sub (X j) (X i), A.periodic_neg]; ring
  have h3 : ∑ i, √(b i) * √(b i) * W'.periodic L (X i - X i) ≤ M' * C₀ * n := by
    have h4 : ∀ i : Fin n, √(b i) * √(b i) * W'.periodic L (X i - X i) ≤ M' * C₀ := by
      intro i
      rw [Real.mul_self_sqrt (hb0 i), sub_self, periodic_eq_rep W' hL]
      have e : rep (0 : Torus d L) = 0 := by
        rw [← norm_eq_zero, norm_rep]; simp
      rw [e, mul_comm M' C₀]
      exact mul_le_mul_of_nonneg (hb' i) ((le_abs_self _).trans hM') (hb0 i)
        ((abs_nonneg _).trans hM')
    refine (Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- pairwise estimate
  have h5 : ∀ i, ∀ j ∈ Ioi i, √(b i) * √(b j) * W'.periodic L (X i - X j)
      + a * βs * θ.periodic L (X i - X j) - M * ε ^ 2 / 2 * ind d L R (X i - X j) ≤
      (b i + b j) / 2 * W.periodic L (X i - X j) := by
    intro i j hj
    have hij : i ≠ j := (mem_Ioi.1 hj).ne
    have e : (b i + b j) / 2 = √(b i) * √(b j) + (√(b i) - √(b j)) ^ 2 / 2 := by
      have e1 := Real.mul_self_sqrt (hb0 i)
      have e2 := Real.mul_self_sqrt (hb0 j)
      linear_combination (-1 / 2) * e1 - (1 / 2) * e2
    have h6 : βs ≤ √(b i) * √(b j) := by
      rw [← Real.mul_self_sqrt hβ]
      exact mul_le_mul (Real.sqrt_le_sqrt (hb i)) (Real.sqrt_le_sqrt (hb j)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    rw [periodic_eq_rep W' hL, periodic_eq_rep θ hL, periodic_eq_rep W hL, e, add_mul]
    have h7 := h0 (rep (X i - X j))
    have h8 : a * βs * θ.toFun (rep (X i - X j)) ≤
        √(b i) * √(b j) * (a * θ.toFun (rep (X i - X j))) := by
      have := mul_le_mul_of_nonneg_right h6 (mul_nonneg ha h7)
      linarith
    have h9 : -(M * ε ^ 2 / 2 * ind d L R (X i - X j)) ≤
        (√(b i) - √(b j)) ^ 2 / 2 * W.toFun (rep (X i - X j)) := by
      rcases le_or_gt ‖rep (X i - X j)‖ R with hR | hR
      · rw [ind_of_le hR, mul_one]
        have h10 := hv i j hij hR
        have h11 : (√(b i) - √(b j)) ^ 2 ≤ ε ^ 2 := by
          rw [← sq_abs (√(b i) - √(b j))]
          exact pow_le_pow_left₀ (abs_nonneg _) h10 2
        have h12 := (abs_le.1 (hM (rep (X i - X j)))).1
        have h13 : (√(b i) - √(b j)) ^ 2 * M ≤ ε ^ 2 * M := mul_le_mul_of_nonneg_right h11 hM0
        have h14 := mul_le_mul_of_nonneg_left h12 (sq_nonneg (√(b i) - √(b j)))
        linarith
      · rw [ind_of_lt hR, interaction_eq_zero W hR]; simp
    rw [hs (rep (X i - X j))] at h9 ⊢
    linarith
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ univ) => Finset.sum_le_sum (h5 i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h6
  have h7 : ∑ i, ∑ j ∈ Ioi i, ind d L R (X i - X j) ≤ ∑ i, ∑ j, ind d L R (X i - X j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun j _ _ => ind_nonneg _ _
  have h8 : M * ε ^ 2 / 2 * ∑ i, ∑ j ∈ Ioi i, ind d L R (X i - X j) ≤
      M * ε ^ 2 / 2 * ∑ i, ∑ j, ind d L R (X i - X j) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have h9 : pairPotential θ X = ∑ i, ∑ j ∈ Ioi i, θ.periodic L (X i - X j) := rfl
  rw [h9]
  linarith

end

/-- (2128-2176): **the weighted interaction dominates the number of close pairs**. The threshold
`εs` depends only on `W` and `βs`; `C` depends in addition on the bound `C₀` of the multipliers. -/
theorem exists_symV_lower (hd : 1 ≤ d) (W : Interaction d R) (D : Decomposition W) {βs : ℝ}
    (hβ : 0 < βs) :
    ∃ (θ : Interaction d R) (εs c₂ CΘ : ℝ), (∀ x, 0 ≤ θ.toFun x) ∧ 0 < εs ∧ 0 < c₂ ∧ 0 ≤ CΘ ∧
      0 < R ∧
      (∀ (L : ℝ) [Fact (0 < L)], 2 * R < L → ∀ (n : ℕ) (X : Config d L n),
        0 ≤ pairPotential θ X ∧ |pairPotential W X| ≤ CΘ * (n + 2 * pairPotential θ X)) ∧
      ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) [Fact (0 < L)], 2 * R < L →
        ∀ m : Multipliers d L βs, (∀ᵐ x, |m.ζ x| ≤ C₀ ∧ ‖m.ξ x‖ ≤ C₀ ∧ |m.β x| ≤ C₀) →
        (m.variation R < ENNReal.ofReal εs ∨ ∀ x, 0 ≤ W.toFun x) →
        ∀ n : ℕ, ∀ᵐ X : Config d L n, c₂ * pairPotential θ X - C * n ≤ symV W m X := by
  obtain ⟨a, r, θ, W', ha, hr, h0, -, h1, hs, hpos, hle⟩ := exists_split W D
  obtain ⟨M, hM0, hM⟩ := exists_interaction_bound W
  obtain ⟨M', hM'0, hM'⟩ := exists_interaction_bound W'
  -- the core has radius at most `R`
  have hrR : r ≤ R := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨x, hx⟩ := exists_norm_eq (Space d) hr.le
    by_contra hR
    have := interaction_eq_zero θ (x := x) (by rw [hx]; exact not_le.1 hR)
    rw [h1 x hx.le] at this
    exact one_ne_zero this
  obtain ⟨C₁, hC₁0, hC₁⟩ := pair_count d (half_pos hr) R
  have hP : ∀ (L : ℝ) [Fact (0 < L)], 2 * R < L → ∀ (n : ℕ) (X : Config d L n),
      ∑ i, ∑ j, ind d L R (X i - X j) ≤ C₁ * (n + 2 * pairPotential θ X) := by
    intro L _ hL n X
    refine (hC₁ L (by linarith) n X).trans (mul_le_mul_of_nonneg_left ?_ hC₁0)
    rw [show 2 * (r / 2) = r by ring]
    exact sum_ind_le θ hL h0 h1 X
  have hΘ : ∀ (L : ℝ) [Fact (0 < L)], 2 * R < L → ∀ (n : ℕ) (X : Config d L n),
      0 ≤ pairPotential θ X := by
    intro L _ hL n X
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rw [periodic_eq_rep θ hL]; exact h0 _
  have hden : 0 < 2 * (M * C₁ + 1) := by positivity
  set ε := √(a * βs / (2 * (M * C₁ + 1))) with hε
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hε2 : M * ε ^ 2 * C₁ ≤ a * βs / 2 := by
    rw [hε, Real.sq_sqrt (by positivity)]
    have : M * (a * βs / (2 * (M * C₁ + 1))) * C₁ = a * βs / 2 * (M * C₁ / (M * C₁ + 1)) := by
      field_simp
    rw [this]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  refine ⟨θ, ε, a * βs / 2, M * C₁, h0, hε0, by positivity, by positivity, hr.trans_le hrR,
    fun L _ hL n X => ⟨hΘ L hL n X, ?_⟩, fun C₀ hC₀ =>
      ⟨M' * C₀ / 2 + M * ε ^ 2 / 2 * C₁, by positivity, fun L _ hL m hm hor n => ?_⟩⟩
  · -- the plain pair potential
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ i, |∑ j ∈ Ioi i, W.periodic L (X i - X j)| ≤
        ∑ j, M * ind d L R (X i - X j) := by
      intro i
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun j _ _ => mul_nonneg hM0 (ind_nonneg _ _))
      rw [periodic_eq_rep W hL]
      rcases le_or_gt ‖rep (X i - X j)‖ R with h4 | h4
      · rw [ind_of_le h4, mul_one]; exact hM _
      · rw [ind_of_lt h4, interaction_eq_zero W h4]; simp
    refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
    simp only [← Finset.mul_sum]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hP L hL n X) hM0
  · have hbd : ∀ᵐ X : Config d L n, ∀ i, |m.β (X i)| ≤ C₀ :=
      ae_all_iff.2 fun i => ae_eval (hm.mono fun _ h => h.2.2) i
    have hlow : ∀ᵐ X : Config d L n, ∀ i, βs ≤ m.β (X i) := ae_all_iff.2 fun i => ae_eval m.lower i
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rcases hor with hvar | hW
    · filter_upwards [ae_variation_lt (n := n) m hvar, hbd, hlow] with X hX hX1 hX2
      have h := weighted_lower hL ha.le hβ.le h0 hs hpos hM (hM' 0) X (fun i => m.β (X i)) hX2
        (fun i => (le_abs_self _).trans (hX1 i)) hX
      have h2 := mul_le_mul_of_nonneg_left (hP L hL n X) (by positivity : 0 ≤ M * ε ^ 2 / 2)
      have h3 := mul_le_mul_of_nonneg_right hε2 (hΘ L hL n X)
      refine le_trans ?_ h
      linarith
    · filter_upwards [hlow] with X hX2
      have h2 : a * βs * pairPotential θ X ≤ symV W m X := by
        rw [pairPotential, symV, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [periodic_eq_rep θ hL, periodic_eq_rep W hL]
        have h3 : βs ≤ (m.β (X i) + m.β (X j)) / 2 := by linarith [hX2 i, hX2 j]
        have h4 := hle hW (rep (X i - X j))
        have h5 := mul_le_mul_of_nonneg_right h3 (hW (rep (X i - X j)))
        have h6 := mul_le_mul_of_nonneg_left h4 hβ.le
        linarith
      have h3 : 0 ≤ a * βs / 2 * pairPotential θ X := mul_nonneg (by positivity) (hΘ L hL n X)
      have h4 : 0 ≤ (M' * C₀ / 2 + M * ε ^ 2 / 2 * C₁) * n := by positivity
      linarith

end NYMomentum.K

end
