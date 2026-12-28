module

public import NYMomentum.Defs.Dist
public import NYMomentum.Defs.Multipliers
public import NYMomentum.Lib.C.FormOps
public import NYMomentum.Lib.G.Analytic
public import NYMomentum.Lib.G.Corner
public import NYMomentum.Lib.G.Range
public import NYMomentum.Support.MarginalMem
public import NYMomentum.Support.MulMemTest

/-!
# Reduction to a single interaction (`l:pair`, tex 711-760)

The equation is tested, at each of the four corners `(xᵢ, yⱼ)`, with the integral over the unused
variables of a test function times the values of `D` at the three other corners.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n N : ℕ} {R βs : ℝ}

/-- `U_β(x, y)` as a complex number. -/
@[expose] noncomputable def pairU (W : Interaction d R) (m : Multipliers d L βs) (x y : Torus d L) : ℂ :=
  (((m.β x + m.β y) / 2 * W.periodic L (x - y) : ℝ) : ℂ)

/-- `U_β` at two particles is a bounded measurable function of the configuration. -/
theorem memLp_pairU (W : Interaction d R) (m : Multipliers d L βs) (k l : Fin N) :
    MemLp (fun Y : Config d L N => pairU W m (Y k) (Y l)) ∞ volume := by
  obtain ⟨c, hC⟩ := m.bdd
  obtain ⟨C', hC'0, hC'⟩ := C.exists_periodic_bound W L
  have hmeas : Measurable fun Y : Config d L N => pairU W m (Y k) (Y l) := by
    have h1 := m.meas.2.2
    have h2 : Measurable (W.periodic L) := (W.continuous_periodic (L := L)).measurable
    have h3 : Measurable fun Y : Config d L N => Y k - Y l :=
      ((continuous_apply k).sub (continuous_apply l)).measurable
    exact Complex.measurable_ofReal.comp ((((h1.comp (measurable_pi_apply k)).add
      (h1.comp (measurable_pi_apply l))).div_const 2).mul (h2.comp h3))
  refine memLp_top_of_bound hmeas.aestronglyMeasurable (c * C') ?_
  filter_upwards [C.ae_eval hC k, C.ae_eval hC l] with Y h1 h2
  rw [pairU, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul ?_ (hC' _) (abs_nonneg _) ((abs_nonneg _).trans h1.2.2)
  rw [abs_le]
  constructor <;> linarith [abs_le.1 h1.2.2, abs_le.1 h2.2.2, (abs_le.1 h1.2.2).1,
    (abs_le.1 h1.2.2).2, (abs_le.1 h2.2.2).1, (abs_le.1 h2.2.2).2]

/-- A bounded measurable function times a continuous function is integrable. -/
theorem integrable_bdd_mul {g f : Config d L N → ℂ} (hg : MemLp g ∞ volume) (hf : Continuous f) :
    Integrable fun Y => g Y * f Y :=
  (integrable_of_continuous hf).mul_of_top_right hg

/-- The mixed difference commutes with integration. -/
theorem integrable_mixed {f : Bool → Bool → Config d L N → ℂ} (hf : ∀ i j, Integrable (f i j)) :
    Integrable (fun Y => mixed fun i j => f i j Y) ∧
      ∫ Y, (mixed fun i j => f i j Y) = mixed fun i j => ∫ Y, f i j Y := by
  have h1 : Integrable fun Y => f false false Y - f false true Y := (hf _ _).sub (hf _ _)
  have h2 : Integrable fun Y => f false false Y - f false true Y - f true false Y := h1.sub (hf _ _)
  refine ⟨h2.add (hf _ _), ?_⟩
  simp only [mixed]
  rw [integral_add h2 (hf _ _), integral_sub h1 (hf _ _), integral_sub (hf _ _) (hf _ _)]

/-- The rectangle identity (e:rectangle), almost everywhere. -/
theorem rectangle (W : Interaction d R) (hn : 2 ≤ n)
    (m : Multipliers d L βs) (q : Dist d L 1) (D F : Config d L n → ℂ)
    (hD : IsAnalytic D) (hF : IsAnalytic F)
    (h : ∀ φ (hφ : φ ∈ Test d L n),
      ∑ j, q.toFun ⟨marginal j (D * φ), marginal_mem j (mul_mem_test hD hφ)⟩
        + ∫ X, ((∑ i, ∑ j ∈ Finset.Ioi i, (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) : ℝ)
            : ℂ) * (D X * φ X) = ∫ X, F X * φ X)
    (A B cof : Bool → Bool → Config d L (n + 2) → ℂ) (Ds : Config d L (n + 2) → ℂ)
    (hA : ∀ i j, A i j = fun Y => D (Y ∘ corner hn i j))
    (hB : ∀ i j, B i j = fun Y => F (Y ∘ corner hn i j))
    (hcof : ∀ i j, cof i j ∈ Test d L (n + 2)) (hDs : ∀ i j, A i j * cof i j = Ds)
    (hDst : Ds ∈ Test d L (n + 2)) :
    (fun Y => mixed (fun i j => pairU W m (Y (cx hn i)) (Y (cy hn j))) * Ds Y) =ᵐ[volume]
      mixed fun i j => B i j * cof i j := by
  have hBc : ∀ i j, Continuous (B i j) := fun i j => by
    rw [hB]; exact an_continuous (an_pullback hF _)
  have hGc : Continuous (mixed fun i j => B i j * cof i j) := by
    have hc := fun i j => (hBc i j).mul (continuous_of_mem_test (hcof i j))
    exact (((hc _ _).sub (hc _ _)).sub (hc _ _)).add (hc _ _)
  have hSm : MemLp (fun Y : Config d L (n + 2) =>
      mixed fun i j => pairU W m (Y (cx hn i)) (Y (cy hn j))) ∞ volume := by
    have hc := fun i j => memLp_pairU (L := L) W m (cx hn i) (cy hn j)
    exact (((hc _ _).sub (hc _ _)).sub (hc _ _)).add (hc _ _)
  have hSD : MemLp (fun Y : Config d L (n + 2) =>
      (mixed fun i j => pairU W m (Y (cx hn i)) (Y (cy hn j))) * Ds Y) ∞ volume := by
    have hDc := continuous_of_mem_test hDst
    exact MemLp.mul (p := ∞) (q := ∞) hSm
      (hDc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hdiff : MemLp ((fun Y : Config d L (n + 2) =>
      (mixed fun i j => pairU W m (Y (cx hn i)) (Y (cy hn j))) * Ds Y) -
        mixed fun i j => B i j * cof i j) 2 volume :=
    (hSD.mono_exponent le_top).sub
      (hGc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  refine (sub_ae_eq_zero _ _).1 (ae_eq_zero_of_integral_test hdiff fun ψ hψ => ?_)
  have hψc := continuous_of_mem_test hψ
  have hDψ : Ds * ψ ∈ Test d L (n + 2) := mul_mem_test' hDst hψ
  have hDψc := continuous_of_mem_test hDψ
  let T : Fin (n + 2) → ℂ := fun l => q.toFun ⟨marginal l (Ds * ψ), marginal_mem l hDψ⟩
  let u : Fin (n + 2) → Fin (n + 2) → ℂ := fun k l =>
    ∫ Y : Config d L (n + 2), pairU W m (Y k) (Y l) * (Ds * ψ) Y
  have hu := fun k l => integrable_bdd_mul (memLp_pairU (L := L) W m k l) hDψc
  have hBi := fun i j => integrable_of_continuous
    ((hBc i j).mul ((continuous_of_mem_test (hcof i j)).mul hψc))
  have key : ∀ i j, ∑ k, T (corner hn i j k) +
      ∑ k, ∑ l ∈ Finset.Ioi k, u (corner hn i j k) (corner hn i j l) =
        ∫ Y, B i j Y * (cof i j Y * ψ Y) := by
    intro i j
    have hinj := corner_injective hn i j
    have hΦ : cof i j * ψ ∈ Test d L (n + 2) := mul_mem_test' (hcof i j) hψ
    have hφ := push_mem_test (corner hn i j) hΦ
    have hpush : D * push (corner hn i j) (cof i j * ψ) = push (corner hn i j) (Ds * ψ) := by
      rw [mul_push hinj, ← hDs i j, hA]
      congr 1
      funext Y
      simp only [Pi.mul_apply]
      ring
    have h0 := h _ hφ
    have h1 : ∀ k, q.toFun ⟨marginal k (D * push (corner hn i j) (cof i j * ψ)),
        marginal_mem k (mul_mem_test hD hφ)⟩ = T (corner hn i j k) := fun k =>
      congrArg q.toFun (Subtype.ext (by
        change marginal k (D * push (corner hn i j) (cof i j * ψ)) = marginal (corner hn i j k) (Ds * ψ)
        rw [hpush, marginal_push hinj k hDψc]))
    have h2 : ∫ X, ((∑ i, ∑ j ∈ Finset.Ioi i, (m.β (X i) + m.β (X j)) / 2 *
          W.periodic L (X i - X j) : ℝ) : ℂ) * (D X * push (corner hn i j) (cof i j * ψ) X) =
        ∑ k, ∑ l ∈ Finset.Ioi k, u (corner hn i j k) (corner hn i j l) := by
      have h3 : ∀ X : Config d L n, ((∑ i, ∑ j ∈ Finset.Ioi i, (m.β (X i) + m.β (X j)) / 2 *
          W.periodic L (X i - X j) : ℝ) : ℂ) * (D X * push (corner hn i j) (cof i j * ψ) X) =
          (∑ k, ∑ l ∈ Finset.Ioi k, pairU W m (X k) (X l)) * push (corner hn i j) (Ds * ψ) X := by
        intro X
        rw [← hpush]
        simp only [pairU, Complex.ofReal_sum, Pi.mul_apply]
      have h4 : ∀ Y : Config d L (n + 2),
          (∑ k, ∑ l ∈ Finset.Ioi k, pairU W m ((Y ∘ corner hn i j) k) ((Y ∘ corner hn i j) l)) *
            (Ds * ψ) Y = ∑ k, ∑ l ∈ Finset.Ioi k,
              pairU W m (Y (corner hn i j k)) (Y (corner hn i j l)) * (Ds * ψ) Y := by
        intro Y
        simp only [Finset.sum_mul, Function.comp_apply]
      have hint : Integrable fun Y : Config d L (n + 2) => ∑ k, ∑ l ∈ Finset.Ioi k,
          pairU W m (Y (corner hn i j k)) (Y (corner hn i j l)) * (Ds * ψ) Y :=
        integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hu _ _
      rw [integral_congr_ae (Eventually.of_forall h3),
        integral_mul_push hinj (fun X => ∑ k, ∑ l ∈ Finset.Ioi k, pairU W m (X k) (X l)) (Ds * ψ)
          (hint.congr (Eventually.of_forall fun Y => (h4 Y).symm)),
        integral_congr_ae (Eventually.of_forall h4), integral_finsetSum _
          fun k _ => integrable_finsetSum _ fun l _ => hu _ _]
      exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => hu _ _
    have h5 : ∫ X, F X * push (corner hn i j) (cof i j * ψ) X = ∫ Y, B i j Y * (cof i j Y * ψ Y) := by
      rw [hB]
      refine integral_mul_push hinj F (cof i j * ψ) ?_
      have := hBi i j
      rw [hB] at this
      exact this
    rw [h2, h5, Finset.sum_congr rfl fun k _ => h1 k] at h0
    exact h0
  have h1 : mixed (fun i j => u (cx hn i) (cy hn j)) =
      mixed fun i j => ∫ Y, B i j Y * (cof i j Y * ψ Y) := by
    rw [← mixed_two hn u]
    have h2 := mixed_one hn T
    simp only [mixed, ← key] at h2 ⊢
    linear_combination -h2
  have h3 : ∀ Y : Config d L (n + 2), ((fun Y : Config d L (n + 2) =>
      (mixed fun i j => pairU W m (Y (cx hn i)) (Y (cy hn j))) * Ds Y) -
        mixed fun i j => B i j * cof i j) Y * ψ Y =
      (mixed fun i j => pairU W m (Y (cx hn i)) (Y (cy hn j)) * (Ds * ψ) Y) -
        mixed fun i j => B i j Y * (cof i j Y * ψ Y) := by
    intro Y
    simp only [mixed, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    ring
  have h4 := integrable_mixed fun i j => hu (cx hn i) (cy hn j)
  have h5 := integrable_mixed (f := fun i j Y => B i j Y * (cof i j Y * ψ Y)) hBi
  rw [integral_congr_ae (Eventually.of_forall h3), integral_sub h4.1 h5.1, h4.2, h5.2]
  exact sub_eq_zero.2 h1

end NYMomentum.G

end
