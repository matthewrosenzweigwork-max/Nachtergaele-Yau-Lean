module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SumIntegralComparisons
public import NYMomentum.Defs.Momentum

/-!
# The normalized Gaussian momentum-lattice bound

`L⁻ᵈ ∑_{k ∈ ℤᵈ} exp(-b |2πk/L|²) ≤ (1 + 1/(2√(πb)))ᵈ` for `b > 0` and `L ≥ 1`, obtained by
comparing the decreasing one-dimensional sum with the Gaussian integral and factoring finite
boxes.
-/

open MeasureTheory

public section

namespace NYMomentum.Shared

/-- A decreasing Gaussian sum over the positive integers is at most the half-line integral. -/
theorem sum_range_gaussian_le {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ j ∈ Finset.range N, Real.exp (-c * ((j : ℝ) + 1) ^ 2) ≤ √(Real.pi / c) / 2 := by
  have hanti : AntitoneOn (fun x : ℝ => Real.exp (-c * x ^ 2)) (Set.Icc 0 (0 + (N : ℝ))) := by
    intro x hx y _ hxy
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ (by linarith))
    exact pow_le_pow_left₀ hx.1 hxy 2
  have h := hanti.sum_le_integral
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at h
  refine h.trans ?_
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N), ← integral_gaussian_Ioi]
  exact setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
    (ae_of_all _ fun x => (Real.exp_pos _).le)
    (ae_of_all _ fun x hx => hx.1)

/-- The one-dimensional Gaussian sum over `ℤ`: summability and the integral comparison. -/
theorem summable_int_gaussian_and_tsum_le {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) ∧
      ∑' k : ℤ, Real.exp (-c * (k : ℝ) ^ 2) ≤ 1 + √(Real.pi / c) := by
  set g : ℕ → ℝ := fun n => Real.exp (-c * ((n : ℝ) + 1) ^ 2) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => (Real.exp_pos _).le
  have hgs : Summable g := summable_of_sum_range_le hg0 (sum_range_gaussian_le hc)
  have hgt : ∑' n, g n ≤ √(Real.pi / c) / 2 :=
    Real.tsum_le_of_sum_range_le hg0 (sum_range_gaussian_le hc)
  have hpos : HasSum (fun n : ℕ => Real.exp (-c * ((n : ℤ) : ℝ) ^ 2)) (∑' n, g n + 1) := by
    have h : HasSum (fun n : ℕ => Real.exp (-c * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2)) (∑' n, g n) := by
      refine hgs.hasSum.congr_fun fun n => ?_
      simp [hg]
    have h' := (hasSum_nat_add_iff (f := fun n : ℕ => Real.exp (-c * ((n : ℤ) : ℝ) ^ 2)) 1).1 h
    simpa using h'
  have hneg : HasSum (fun n : ℕ => Real.exp (-c * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2))
      (∑' n, g n) := by
    refine hgs.hasSum.congr_fun fun n => ?_
    simp only [hg]
    congr 1
    push_cast
    ring
  have hZ : HasSum (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2))
      (∑' n, g n + 1 + ∑' n, g n) :=
    HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) hpos hneg
  refine ⟨hZ.summable, ?_⟩
  rw [hZ.tsum_eq]
  linarith

/-- A product Gaussian sum over `ℤᵈ` is bounded by the `d`-th power of the one-dimensional sum. -/
theorem summable_pi_prod_and_tsum_le {d : ℕ} {f : ℤ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hf : Summable f) :
    Summable (fun k : Fin d → ℤ => ∏ i, f (k i)) ∧
      ∑' k : Fin d → ℤ, ∏ i, f (k i) ≤ (∑' k, f k) ^ d := by
  have h0 : ∀ k : Fin d → ℤ, 0 ≤ ∏ i, f (k i) := fun k => Finset.prod_nonneg fun i _ => hf0 _
  have hbound : ∀ s : Finset (Fin d → ℤ), ∑ k ∈ s, ∏ i, f (k i) ≤ (∑' k, f k) ^ d := by
    intro s
    set t : Fin d → Finset ℤ := fun i => s.image fun k => k i with ht
    have hsub : s ⊆ Fintype.piFinset t := fun k hk =>
      Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem (fun k => k i) hk
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => h0 k).trans ?_
    rw [← Finset.prod_univ_sum t fun _ => f]
    calc ∏ i, ∑ k ∈ t i, f k ≤ ∏ _i : Fin d, ∑' k, f k :=
          Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun k _ => hf0 k)
            fun i _ => hf.sum_le_tsum _ fun k _ => hf0 k
      _ = (∑' k, f k) ^ d := by simp
  exact ⟨summable_of_sum_le h0 hbound, Real.tsum_le_of_sum_le h0 hbound⟩

/-- The Gaussian weight of a lattice momentum factors over the coordinates. -/
theorem exp_neg_mul_norm_momentum_sq {d : ℕ} (b L : ℝ) (k : Mode d) :
    Real.exp (-b * ‖momentum L k‖ ^ 2)
      = ∏ i, Real.exp (-(b * (2 * Real.pi / L) ^ 2) * (k i : ℝ) ^ 2) := by
  rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [momentum]
  ring

/-- **The normalized Gaussian momentum-lattice bound.** -/
theorem gaussian_lattice_sum_le {d : ℕ} {b L : ℝ} (hb : 0 < b) (hL : 1 ≤ L) :
    Summable (fun k : Mode d => Real.exp (-b * ‖momentum L k‖ ^ 2)) ∧
    (L ^ d)⁻¹ * ∑' k : Mode d, Real.exp (-b * ‖momentum L k‖ ^ 2)
      ≤ (1 + 1 / (2 * √(Real.pi * b))) ^ d := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  set c : ℝ := b * (2 * Real.pi / L) ^ 2 with hcdef
  have hc : 0 < c := by
    have : 0 < 2 * Real.pi / L := by positivity
    positivity
  obtain ⟨h1s, h1t⟩ := summable_int_gaussian_and_tsum_le hc
  obtain ⟨hds, hdt⟩ := summable_pi_prod_and_tsum_le (d := d) (fun _ => (Real.exp_pos _).le) h1s
  have hfun : (fun k : Mode d => Real.exp (-b * ‖momentum L k‖ ^ 2))
      = fun k : Fin d → ℤ => ∏ i, Real.exp (-c * (k i : ℝ) ^ 2) :=
    funext fun k => exp_neg_mul_norm_momentum_sq b L k
  refine ⟨hfun ▸ hds, ?_⟩
  have hsqrt : √(Real.pi / c) = L * (1 / (2 * √(Real.pi * b))) := by
    have hs : 0 < √(Real.pi * b) := by
      have := Real.pi_pos
      positivity
    have hsq : √(Real.pi * b) ^ 2 = Real.pi * b := by
      have := Real.pi_pos
      exact Real.sq_sqrt (by positivity)
    rw [Real.sqrt_eq_iff_mul_self_eq (div_nonneg Real.pi_pos.le hc.le) (by positivity)]
    have hπ := Real.pi_ne_zero
    rw [hcdef]
    field_simp
    rw [hsq]
  have hstep : ∑' k : Mode d, Real.exp (-b * ‖momentum L k‖ ^ 2)
      ≤ (L * (1 + 1 / (2 * √(Real.pi * b)))) ^ d := by
    rw [hfun]
    refine hdt.trans (pow_le_pow_left₀ (tsum_nonneg fun _ => (Real.exp_pos _).le)
      (h1t.trans ?_) d)
    rw [hsqrt, mul_add, mul_one]
    linarith
  rw [mul_pow] at hstep
  rw [inv_mul_le_iff₀ (pow_pos hL0 d)]
  exact hstep

end NYMomentum.Shared

end
