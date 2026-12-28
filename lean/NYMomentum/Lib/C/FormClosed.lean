module

public import NYMomentum.Lib.C.FormBounds
public import NYMomentum.Lib.C.Momentum

/-!
# Equivalence of the form norm with the `H¹` norm, and closedness
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- After a constant shift the form norm is equivalent to the `H¹` norm. -/
theorem exists_form_equiv (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ c > 0, ∃ s C : ℝ, ∀ (f : L2 d L n) (D : Fin n → Fin d → L2 d L n),
      c * (‖f‖ ^ 2 + ∑ j, ∑ i, ‖D j i‖ ^ 2) ≤ (localForm W m f f D D).re + s * ‖f‖ ^ 2 ∧
      (localForm W m f f D D).re + s * ‖f‖ ^ 2 ≤ C * (‖f‖ ^ 2 + ∑ j, ∑ i, ‖D j i‖ ^ 2) := by
  obtain ⟨C, hC⟩ := m.bdd
  obtain ⟨CV, hCV, hV⟩ := exists_symV_bound W m n
  obtain ⟨C', hC', hU⟩ := exists_upper_bound W m n
  have hs : 0 ≤ (d * (C ^ 2 / βs) + |C|) * n + CV + βs / 4 := by positivity
  refine ⟨βs / 4, by positivity, (d * (C ^ 2 / βs) + |C|) * n + CV + βs / 4,
    C' + ((d * (C ^ 2 / βs) + |C|) * n + CV + βs / 4), fun f D => ⟨?_, ?_⟩⟩
  · have h := lower_bound hβ W m hC f D
    have hv := (abs_le.1 (hV f)).1
    linarith
  · have h := (abs_le.1 (hU f D)).2
    have h2 : 0 ≤ ((d * (C ^ 2 / βs) + |C|) * n + CV + βs / 4) * ∑ j, ∑ i, ‖D j i‖ ^ 2 :=
      mul_nonneg hs (by positivity)
    linarith

/-- The form is closed on `H¹`. -/
theorem form_closed (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs)
    (f : ℕ → L2 d L n) (D : ℕ → Fin n → Fin d → L2 d L n) (h : ∀ k, IsMomentum (f k) (D k))
    (φ : L2 d L n) (hφ : Tendsto f atTop (𝓝 φ))
    (hC : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      (localForm W m (f k - f l) (f k - f l) (D k - D l) (D k - D l)).re < ε) :
    ∃ Dφ, IsMomentum φ Dφ ∧
      Tendsto (fun k => (localForm W m (f k - φ) (f k - φ) (D k - Dφ) (D k - Dφ)).re)
        atTop (𝓝 0) := by
  obtain ⟨c, hc, s, C, hE⟩ := exists_form_equiv hβ W m n
  have hcau (j : Fin n) (i : Fin d) : CauchySeq fun k => D k j i := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < c * ε ^ 2 / 2 := by positivity
    obtain ⟨N, hN⟩ := hC _ hδ
    have hs : 0 < |s| + 1 := by positivity
    obtain ⟨N', hN'⟩ := Metric.cauchySeq_iff.1 hφ.cauchySeq (√(c * ε ^ 2 / 2 / (|s| + 1)))
      (Real.sqrt_pos.2 (by positivity))
    refine ⟨max N N', fun k hk l hl => ?_⟩
    have h1 := hN k (le_of_max_le_left hk) l (le_of_max_le_left hl)
    have h2 := hN' k (le_of_max_le_right hk) l (le_of_max_le_right hl)
    rw [dist_eq_norm] at h2 ⊢
    have h3 : ‖f k - f l‖ ^ 2 < c * ε ^ 2 / 2 / (|s| + 1) := by
      have := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [lt_div_iff₀ hs] at h3
    have h4 := (hE (f k - f l) (D k - D l)).1
    have h5 : ‖D k j i - D l j i‖ ^ 2 ≤ ∑ j, ∑ i, ‖(D k - D l) j i‖ ^ 2 :=
      (Finset.single_le_sum (f := fun i => ‖(D k - D l) j i‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j => ∑ i, ‖(D k - D l) j i‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    have h6 : s * ‖f k - f l‖ ^ 2 ≤ |s| * ‖f k - f l‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self s) (sq_nonneg _)
    have h7 : c * ‖D k j i - D l j i‖ ^ 2 < c * ε ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h5 hc.le, mul_nonneg hc.le (sq_nonneg ‖f k - f l‖),
        sq_nonneg ‖f k - f l‖]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left h7 hc.le)
  choose D₀ hD₀ using fun j i => cauchySeq_tendsto_of_complete (hcau j i)
  refine ⟨D₀, isMomentum_of_tendsto h hφ hD₀, ?_⟩
  have t1 : Tendsto (fun k => ‖f k - φ‖ ^ 2) atTop (𝓝 0) := by
    have := ((hφ.sub_const φ).norm).pow 2
    simpa using this
  have t2 : Tendsto (fun k => ∑ j, ∑ i, ‖(D k - D₀) j i‖ ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun k => ∑ j, ∑ i, ‖(D k - D₀) j i‖ ^ 2) atTop
        (𝓝 (∑ _j : Fin n, ∑ _i : Fin d, (0 : ℝ))) :=
      tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => by
        have := (((hD₀ j i).sub_const (D₀ j i)).norm).pow 2
        simpa using this
    simpa using this
  have t3 := (t1.add t2).const_mul c |>.sub (t1.const_mul s)
  have t4 := (t1.add t2).const_mul C |>.sub (t1.const_mul s)
  simp only [add_zero, mul_zero, sub_zero] at t3 t4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le t3 t4 (fun k => ?_) fun k => ?_
  · have := (hE (f k - φ) (D k - D₀)).1
    simp only; linarith
  · have := (hE (f k - φ) (D k - D₀)).2
    simp only; linarith

end NYMomentum.C

end
