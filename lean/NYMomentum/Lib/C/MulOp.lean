module

public import NYMomentum.Defs.L2
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic

/-!
# Multiplication by a bounded measurable real function on `L²(Λ^n)`

`mulOp a` is the bounded operator `f ↦ a f` when `a` is essentially bounded and measurable
(`BddMeas a`), and `0` otherwise. It turns every term of `localForm` into an inner product.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- An essentially bounded measurable real function on the configuration space. -/
def BddMeas (a : Config d L n → ℝ) : Prop := MemLp (fun X => (a X : ℂ)) ∞ volume

theorem bddMeas_of_bound {a : Config d L n → ℝ} (ha : Measurable a) {C : ℝ}
    (hC : ∀ᵐ X, |a X| ≤ C) : BddMeas a :=
  memLp_top_of_bound (Complex.measurable_ofReal.comp ha).aestronglyMeasurable C
    (hC.mono fun X h => by simpa using h)

open Classical in
/-- Multiplication by `a` as a bounded operator on `L²`. -/
def mulOp (a : Config d L n → ℝ) : L2 d L n →L[ℂ] L2 d L n :=
  if h : BddMeas a then Lp.multiplicationOperator (MemLp.toLp _ h) else 0

variable {a : Config d L n → ℝ}

theorem coeFn_mulOp (h : BddMeas a) (f : L2 d L n) :
    (mulOp a f : Config d L n → ℂ) =ᵐ[volume] fun X => (a X : ℂ) * f X := by
  rw [mulOp, dite_eq_left h]
  filter_upwards [Lp.multiplicationOperator_ae (MemLp.toLp _ h) f, MemLp.coeFn_toLp h] with X h1 h2
  rw [h1, h2, smul_eq_mul]

theorem inner_mulOp (h : BddMeas a) (f g : L2 d L n) :
    ⟪f, mulOp a g⟫_ℂ = ∫ X, (a X : ℂ) * (conj (f X) * g X) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp h g] with X hX
  rw [hX, RCLike.inner_apply]; ring

theorem integrable_mulOp (h : BddMeas a) (f g : L2 d L n) :
    Integrable fun X => (a X : ℂ) * (conj (f X) * g X) := by
  refine (L2.integrable_inner (𝕜 := ℂ) f (mulOp a g)).congr ?_
  filter_upwards [coeFn_mulOp h g] with X hX
  rw [hX, RCLike.inner_apply]; ring

/-- Multiplication by a real function is symmetric. -/
theorem inner_mulOp_symm (f g : L2 d L n) : ⟪mulOp a f, g⟫_ℂ = ⟪f, mulOp a g⟫_ℂ := by
  by_cases h : BddMeas a
  · rw [← inner_conj_symm, inner_mulOp h, inner_mulOp h, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
  · simp [mulOp, h]

/-- A pointwise lower bound of the symbol is a lower bound of the quadratic form. -/
theorem mul_norm_sq_le_re_inner_mulOp (h : BddMeas a) {c : ℝ} (hc : ∀ᵐ X, c ≤ a X)
    (f : L2 d L n) : c * ‖f‖ ^ 2 ≤ (⟪f, mulOp a f⟫_ℂ).re := by
  have h1 : (⟪f, mulOp a f⟫_ℂ).re = ∫ X, a X * ‖f X‖ ^ 2 := by
    rw [inner_mulOp h, ← RCLike.re_eq_complex_re, ← integral_re (integrable_mulOp h f f)]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    exact_mod_cast Complex.ofReal_re _
  have hi : Integrable fun X => ‖f X‖ ^ 2 := (Lp.memLp f).integrable_norm_pow (by simp)
  have h2 : ‖f‖ ^ 2 = ∫ X, ‖f X‖ ^ 2 := by
    have := @inner_self_eq_norm_sq ℂ _ _ _ _ f
    rw [← this, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (f X)
  have hi' : Integrable fun X => a X * ‖f X‖ ^ 2 := by
    refine (integrable_mulOp h f f).re.congr (Eventually.of_forall fun X => ?_)
    simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    exact_mod_cast Complex.ofReal_re _
  rw [h1, h2, ← integral_const_mul]
  refine integral_mono_ae (hi.const_mul c) hi' ?_
  filter_upwards [hc] with X hX
  exact mul_le_mul_of_nonneg_right hX (sq_nonneg _)

/-- The operator norm bound from a pointwise bound of the symbol. -/
theorem norm_mulOp_apply_le {C : ℝ} (hC : ∀ᵐ X, |a X| ≤ C) (f : L2 d L n) :
    ‖mulOp a f‖ ≤ |C| * ‖f‖ := by
  by_cases h : BddMeas a
  · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_mulOp h f, hC] with X hX hC
    rw [hX, norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using hC.trans (le_abs_self C)) (norm_nonneg _)
  · have : mulOp a f = 0 := by simp [mulOp, h]
    rw [this, norm_zero]; positivity

theorem norm_inner_mulOp_le {C : ℝ} (hC : ∀ᵐ X, |a X| ≤ C) (f g : L2 d L n) :
    ‖⟪f, mulOp a g⟫_ℂ‖ ≤ |C| * (‖f‖ * ‖g‖) :=
  (norm_inner_le_norm _ _).trans (by
    nlinarith [norm_mulOp_apply_le hC g, norm_nonneg f, norm_nonneg g])

end NYMomentum.C

end
