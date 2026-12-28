module

public import NYMomentum.Lib.C.FormOps

/-!
# Upper and lower bounds of the local form

The estimates (884-893) of the source, for arbitrary `f`, `D` in `L²`: with `|ζ|, |ξ|, |β| ≤ C`
and `β ≥ βs > 0`, Young's inequality gives
`re 𝔨(f,f) ≥ (βs/4) ∑ ‖D‖² - n (d C²/βs + C) ‖f‖² + re ⟪f, V f⟫`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- The diagonal of the local form. -/
theorem re_localForm_self (W : Interaction d R) (m : Multipliers d L βs) (f : L2 d L n)
    (D : Fin n → Fin d → L2 d L n) :
    (localForm W m f f D D).re =
      (1 / 2 : ℝ) * ∑ j, ∑ i, (⟪D j i, mulOp (symB m j) (D j i)⟫_ℂ).re
      - ∑ j, ∑ i, (⟪f, mulOp (symX m j i) (D j i)⟫_ℂ).re
      - ∑ j, (⟪f, mulOp (symZ m j) f⟫_ℂ).re + (⟪f, mulOp (symV W m) f⟫_ℂ).re := by
  have h (j : Fin n) (i : Fin d) : (⟪D j i, mulOp (symX m j i) f⟫_ℂ).re =
      (⟪f, mulOp (symX m j i) (D j i)⟫_ℂ).re := by
    rw [← inner_mulOp_symm, ← inner_conj_symm, Complex.conj_re]
  have h2 (z : ℂ) : ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [localForm_eq]
  simp only [Complex.add_re, Complex.sub_re, h2, Complex.re_sum, h, ← two_mul, ← Finset.mul_sum]
  ring

/-- The lower bound with an explicit constant, linear in the number of particles apart from the
interaction. -/
theorem lower_bound (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) {C : ℝ}
    (hC : ∀ᵐ x, |m.ζ x| ≤ C ∧ ‖m.ξ x‖ ≤ C ∧ |m.β x| ≤ C) (f : L2 d L n)
    (D : Fin n → Fin d → L2 d L n) :
    βs / 4 * ∑ j, ∑ i, ‖D j i‖ ^ 2 - (d * (C ^ 2 / βs) + |C|) * n * ‖f‖ ^ 2 +
      (⟪f, mulOp (symV W m) f⟫_ℂ).re ≤ (localForm W m f f D D).re := by
  rw [re_localForm_self]
  have h1 (j : Fin n) (i : Fin d) : βs / 4 * ‖D j i‖ ^ 2 - C ^ 2 / βs * ‖f‖ ^ 2 ≤
      (1 / 2 : ℝ) * (⟪D j i, mulOp (symB m j) (D j i)⟫_ℂ).re -
        (⟪f, mulOp (symX m j i) (D j i)⟫_ℂ).re := by
    have a1 := mul_norm_sq_le_re_inner_mulOp (bddMeas_symB m j) (ae_eval m.lower j) (D j i)
    have a2 := (Complex.abs_re_le_norm _).trans
      (norm_inner_mulOp_le (symX_bound (n := n) m hC j i) f (D j i))
    have a3 := (abs_le.1 a2).2
    have a4 : |C| * (‖f‖ * ‖D j i‖) ≤ βs / 4 * ‖D j i‖ ^ 2 + C ^ 2 / βs * ‖f‖ ^ 2 := by
      have := sq_nonneg (√βs / 2 * ‖D j i‖ - |C| / √βs * ‖f‖)
      have hs : √βs ^ 2 = βs := Real.sq_sqrt hβ.le
      have hs0 : √βs ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
      have e : (√βs / 2 * ‖D j i‖ - |C| / √βs * ‖f‖) ^ 2 =
          √βs ^ 2 / 4 * ‖D j i‖ ^ 2 + |C| ^ 2 / √βs ^ 2 * ‖f‖ ^ 2 - |C| * (‖f‖ * ‖D j i‖) := by
        field_simp; ring
      rw [e, hs, sq_abs] at this
      linarith
    linarith
  have h2 (j : Fin n) : (⟪f, mulOp (symZ m j) f⟫_ℂ).re ≤ |C| * ‖f‖ ^ 2 := by
    have := (Complex.abs_re_le_norm _).trans (norm_inner_mulOp_le (symZ_bound (n := n) m hC j) f f)
    rw [sq]; exact (abs_le.1 this).2
  have s1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 j i
  have s2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at s1 s2
  linarith

/-- The interaction term is bounded. -/
theorem exists_symV_bound (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ CV : ℝ, 0 ≤ CV ∧ ∀ f : L2 d L n, |(⟪f, mulOp (symV W m) f⟫_ℂ).re| ≤ CV * ‖f‖ ^ 2 := by
  obtain ⟨C, hC⟩ := m.bdd
  obtain ⟨CW, -, hW⟩ := exists_periodic_bound W L
  refine ⟨|∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, C * CW|, abs_nonneg _, fun f => ?_⟩
  rw [sq]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_mulOp_le (symV_bound (n := n) m hC W hW) f f)

/-- The interaction term is nonnegative for a nonnegative potential. -/
theorem symV_nonneg (hβ : 0 < βs) (W : Interaction d R) (h0 : ∀ x, 0 ≤ W.toFun x)
    (m : Multipliers d L βs) (f : L2 d L n) : 0 ≤ (⟪f, mulOp (symV W m) f⟫_ℂ).re := by
  have := mul_norm_sq_le_re_inner_mulOp (c := 0) (bddMeas_symV W m) (f := f) ?_
  · simpa using this
  · filter_upwards [ae_all_iff.2 fun j => ae_eval (n := n) m.lower j] with X hX
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hi := hX i; have hj := hX j
    exact mul_nonneg (by linarith) (tsum_nonneg fun k => h0 _)

/-- The diagonal of the form is bounded by the `H¹` norm. -/
theorem exists_upper_bound (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : L2 d L n) (D : Fin n → Fin d → L2 d L n),
      |(localForm W m f f D D).re| ≤ C * (‖f‖ ^ 2 + ∑ j, ∑ i, ‖D j i‖ ^ 2) := by
  obtain ⟨C, hC⟩ := m.bdd
  obtain ⟨CV, hCV, hV⟩ := exists_symV_bound W m n
  refine ⟨2 * |C| + |C| * (n * d) + |C| * n + CV, by positivity, fun f D => ?_⟩
  rw [re_localForm_self]
  set S := ∑ j, ∑ i, ‖D j i‖ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have h1 (j : Fin n) (i : Fin d) : |(⟪D j i, mulOp (symB m j) (D j i)⟫_ℂ).re| ≤
      |C| * ‖D j i‖ ^ 2 := by
    rw [sq]; exact (Complex.abs_re_le_norm _).trans (norm_inner_mulOp_le (symB_bound m hC j) _ _)
  have h2 (j : Fin n) (i : Fin d) : |(⟪f, mulOp (symX m j i) (D j i)⟫_ℂ).re| ≤
      |C| * ‖f‖ ^ 2 + |C| * ‖D j i‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans
      ((norm_inner_mulOp_le (symX_bound (n := n) m hC j i) _ _).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    nlinarith [sq_nonneg (‖f‖ - ‖D j i‖), sq_nonneg (‖f‖), sq_nonneg (‖D j i‖)]
  have h3 (j : Fin n) : |(⟪f, mulOp (symZ m j) f⟫_ℂ).re| ≤ |C| * ‖f‖ ^ 2 := by
    rw [sq]; exact (Complex.abs_re_le_norm _).trans (norm_inner_mulOp_le (symZ_bound m hC j) _ _)
  have s1 : |∑ j, ∑ i, (⟪D j i, mulOp (symB m j) (D j i)⟫_ℂ).re| ≤ |C| * S := by
    rw [hS, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h1 j i)
  have s2 : |∑ j, ∑ i, (⟪f, mulOp (symX m j i) (D j i)⟫_ℂ).re| ≤
      |C| * (n * d) * ‖f‖ ^ 2 + |C| * S := by
    have : |C| * (n * d) * ‖f‖ ^ 2 + |C| * S =
        ∑ j : Fin n, ∑ i : Fin d, (|C| * ‖f‖ ^ 2 + |C| * ‖D j i‖ ^ 2) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hS]
      ring
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h2 j i)
  have s3 : |∑ j, (⟪f, mulOp (symZ m j) f⟫_ℂ).re| ≤ |C| * n * ‖f‖ ^ 2 := by
    have : |C| * n * ‖f‖ ^ 2 = ∑ _j : Fin n, |C| * ‖f‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [this]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h3 j)
  have s4 := hV f
  have t1 : 0 ≤ |C| * ‖f‖ ^ 2 := by positivity
  have t2 : 0 ≤ (|C| * (n * d) + |C| * n + CV) * S := by positivity
  have t3 : 0 ≤ |C| * S := by positivity
  rw [abs_le] at s1 s2 s3 s4 ⊢
  constructor <;> nlinarith

end NYMomentum.C

end
