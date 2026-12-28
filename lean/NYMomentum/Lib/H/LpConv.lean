module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exponential convergence in `L^p` and products

Exponential convergence in `L^p` and in `L^q` gives exponential convergence of the products in
`L^r`, `1/r = 1/p + 1/q`, also for `r < 1`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.H

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {M : ℕ → ℝ}

/-- `u_i → f` in `L^p(μ)` with an error exponentially small in `M_i`. -/
@[expose] def ExpConv (M : ℕ → ℝ) (μ : Measure α) (p : ℝ≥0∞) (u : ℕ → α → ℂ) (f : α → ℂ) : Prop :=
  (∀ i, AEStronglyMeasurable (u i) μ) ∧ AEStronglyMeasurable f μ ∧ eLpNorm f p μ < ∞ ∧
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ i,
      eLpNorm (fun x => u i x - f x) p μ ≤ ENNReal.ofReal (C * Real.exp (-c * M i))

theorem ExpConv.mul (hM : ∀ i, 0 ≤ M i) {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {u v : ℕ → α → ℂ} {f g : α → ℂ} (hu : ExpConv M μ p u f) (hv : ExpConv M μ q v g) :
    ExpConv M μ r (fun i x => u i x * v i x) fun x => f x * g x := by
  obtain ⟨u1, u2, u3, C, c, hC, hc, u4⟩ := hu
  obtain ⟨v1, v2, v3, C', c', hC', hc', v4⟩ := hv
  have hold {φ ψ : α → ℂ} (h1 : AEStronglyMeasurable φ μ) (h2 : AEStronglyMeasurable ψ μ) :
      eLpNorm (fun x => φ x * ψ x) r μ ≤ eLpNorm φ p μ * eLpNorm ψ q μ :=
    eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) h1 h2
  refine ⟨fun i => (u1 i).mul (v1 i), u2.mul v2,
    (hold u2 v2).trans_lt (ENNReal.mul_lt_top u3 v3), ?_⟩
  set κ := (ENNReal.LpAddConst r).toReal with hκ
  have hκ' : ENNReal.LpAddConst r = ENNReal.ofReal κ := (ENNReal.ofReal_toReal (ENNReal.LpAddConst_lt_top r).ne).symm
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
  set F := (eLpNorm f p μ).toReal with hF
  have hF' : eLpNorm f p μ = ENNReal.ofReal F := (ENNReal.ofReal_toReal u3.ne).symm
  have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
  set E := (eLpNorm g q μ).toReal with hE
  have hE' : eLpNorm g q μ = ENNReal.ofReal E := (ENNReal.ofReal_toReal v3.ne).symm
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  refine ⟨κ * (C * C' + κ * (F * C' + C * E)), min c c', by positivity, lt_min hc hc', fun i => ?_⟩
  set x := Real.exp (-(min c c') * M i) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := by
    rw [hx, Real.exp_le_one_iff]
    nlinarith [mul_nonneg (lt_min hc hc').le (hM i)]
  have a1 : eLpNorm (fun y => u i y - f y) p μ ≤ ENNReal.ofReal (C * x) := by
    refine (u4 i).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left c c') (hM i)]
  have a2 : eLpNorm (fun y => v i y - g y) q μ ≤ ENNReal.ofReal (C' * x) := by
    refine (v4 i).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC'
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right c c') (hM i)]
  have hum := (u1 i).sub u2
  have hvm := (v1 i).sub v2
  have e : (fun y => u i y * v i y - f y * g y) = (fun y => (u i y - f y) * (v i y - g y)) +
      ((fun y => f y * (v i y - g y)) + fun y => (u i y - f y) * g y) := by
    funext y; simp only [Pi.add_apply]; ring
  rw [e]
  calc _ ≤ ENNReal.LpAddConst r * (eLpNorm (fun y => (u i y - f y) * (v i y - g y)) r μ +
        ENNReal.LpAddConst r * (eLpNorm (fun y => f y * (v i y - g y)) r μ +
          eLpNorm (fun y => (u i y - f y) * g y) r μ)) := by
        refine (eLpNorm_add_le' _).trans ?_
        gcongr
        exact eLpNorm_add_le' _
    _ ≤ ENNReal.ofReal κ * (ENNReal.ofReal (C * x) * ENNReal.ofReal (C' * x) +
        ENNReal.ofReal κ * (ENNReal.ofReal F * ENNReal.ofReal (C' * x) +
          ENNReal.ofReal (C * x) * ENNReal.ofReal E)) := by
        rw [hκ']
        gcongr
        · exact (hold hum hvm).trans (mul_le_mul' a1 a2)
        · exact (hold u2 hvm).trans (mul_le_mul' hF'.le a2)
        · exact (hold hum v2).trans (mul_le_mul' a1 hE'.le)
    _ = ENNReal.ofReal (κ * (C * x * (C' * x) + κ * (F * (C' * x) + C * x * E))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : C * x * (C' * x) ≤ C * C' * x := by
          calc C * x * (C' * x) = C * C' * x * x := by ring
            _ ≤ C * C' * x * 1 := by gcongr
            _ = _ := mul_one _
        calc _ ≤ κ * (C * C' * x + κ * (F * (C' * x) + C * x * E)) := by gcongr
          _ = _ := by ring

end NYMomentum.H

end
