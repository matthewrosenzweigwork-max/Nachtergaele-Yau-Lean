module

public import NYMomentum.Lib.H.TrigFn
public import NYMomentum.Lib.K.Coercive
public import NYMomentum.Lib.K.ErrAt
public import NYMomentum.Lib.L.Homog

/-!
# Densities averaged over the translations

Averages of weighted particle numbers over the translation, and the estimate of a weighted number by
the integral of the weight, up to the kinetic energy.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs R : ℝ}

/-- The joint integrand of an averaged weighted number is integrable. -/
theorem integrable_prod_nw {g : Torus d L → Torus d L → ℝ}
    (hg : Measurable fun p : Torus d L × Torus d L => g p.1 p.2) {B : ℝ} (hB : ∀ y x, |g y x| ≤ B)
    (ψ : L2 d L (n + 1)) :
    Integrable (fun p : Torus d L × Config d L (n + 1) => g p.1 (p.2 0) * ‖ψ p.2‖ ^ 2)
      ((nvol d L).prod volume) := by
  have h1 : Integrable (fun p : Torus d L × Config d L (n + 1) => ‖ψ p.2‖ ^ 2)
      ((nvol d L).prod volume) :=
    ((Lp.memLp ψ).integrable_norm_pow (by norm_num)).comp_snd (nvol d L)
  refine h1.bdd_mul (c := B) ?_ (ae_of_all _ fun p => hB _ _)
  exact (hg.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp
    measurable_snd))).aestronglyMeasurable

/-- Averaged numbers are integrable. -/
theorem integrable_avg_nw {g : Torus d L → Torus d L → ℝ}
    (hg : Measurable fun p : Torus d L × Torus d L => g p.1 p.2) {B : ℝ} (hB : ∀ y x, |g y x| ≤ B)
    (ψ : L2 d L (n + 1)) : Integrable (fun y => nw (g y) ψ) (nvol d L) :=
  (integrable_prod_nw hg hB ψ).integral_prod_left.const_mul _

/-- **Averages of weighted numbers.** -/
theorem avg_nw {g : Torus d L → Torus d L → ℝ}
    (hg : Measurable fun p : Torus d L × Torus d L => g p.1 p.2) {B : ℝ} (hB : ∀ y x, |g y x| ≤ B)
    (ψ : L2 d L (n + 1)) :
    ∫ y, nw (g y) ψ ∂nvol d L = nw (fun x => ∫ y, g y x ∂nvol d L) ψ := by
  simp only [nw]
  rw [integral_const_mul, integral_integral_swap (integrable_prod_nw hg hB ψ)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun X => integral_mul_const _ _)

/-- A bounded weight. -/
theorem nw_le_const {w : Torus d L → ℝ} (hw : BW w) {H : ℝ} (h : ∀ x, w x ≤ H)
    (ψ : L2 d L (n + 1)) : nw w ψ ≤ H * (((n : ℝ) + 1) * ‖ψ‖ ^ 2) := by
  refine (nw_mono hw (BW.const H) h ψ).trans (le_of_eq ?_)
  rw [nw, integral_const_mul, integral_norm_sq]
  ring

/-- The squared triangle inequality for weighted numbers. -/
theorem nw_add_le {w : Torus d L → ℝ} (hw : BW w) (h0 : ∀ x, 0 ≤ w x) (φ χ : L2 d L (n + 1)) :
    nw w (φ + χ) ≤ 2 * nw w φ + 2 * nw w χ := by
  have h : ∫ X, w (X 0) * ‖(φ + χ) X‖ ^ 2 ≤
      ∫ X, (2 * (w (X 0) * ‖φ X‖ ^ 2) + 2 * (w (X 0) * ‖χ X‖ ^ 2)) := by
    refine integral_mono_ae (integrable_nw hw _)
      (((integrable_nw hw φ).const_mul 2).add ((integrable_nw hw χ).const_mul 2)) ?_
    filter_upwards [Lp.coeFn_add φ χ] with X hX
    rw [hX, Pi.add_apply]
    have h1 : ‖φ X + χ X‖ ^ 2 ≤ 2 * ‖φ X‖ ^ 2 + 2 * ‖χ X‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (φ X) (χ X)) 2
      nlinarith [sq_nonneg (‖φ X‖ - ‖χ X‖)]
    have h3 := mul_le_mul_of_nonneg_left h1 (h0 (X 0))
    linarith
  rw [integral_add ((integrable_nw hw φ).const_mul 2) ((integrable_nw hw χ).const_mul 2),
    integral_const_mul, integral_const_mul] at h
  have h4 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
  rw [nw, nw, nw]
  linarith

/-- The one-particle modes below a cutoff. -/
def ms (d : ℕ) (L : ℝ) [Fact (0 < L)] (M : ℝ) : Finset (Mode d) := by
  classical exact (H.modes d L 1 M).image fun K => K 0

theorem mem_ms {M : ℝ} {k : Mode d} : k ∈ ms d L M ↔ ‖momentum L k‖ ≤ M := by
  classical
  rw [ms, Finset.mem_image]
  constructor
  · rintro ⟨K, hK, rfl⟩
    exact H.mem_modeSet.1 (H.mem_modes.1 hK) 0
  · intro h
    exact ⟨fun _ => k, H.mem_modes.2 (H.mem_modeSet.2 fun _ => h), rfl⟩

/-- The number of modes per volume. -/
theorem card_ms_le (hL : 1 ≤ L) {M : ℝ} (hM : 0 ≤ M) :
    (L ^ d)⁻¹ * ((ms d L M).card : ℝ) ≤ (2 * (1 + M)) ^ d := by
  classical
  have hL0 : 0 < L := Fact.out
  have h1 : ((ms d L M).card : ℝ) ≤ ((L + 1) * (1 + M)) ^ d := by
    have h2 : ((ms d L M).card : ℝ) ≤ ((H.modes d L 1 M).card : ℝ) := by
      rw [ms]; exact_mod_cast Finset.card_image_le
    have h3 := H.card_modes_le (d := d) (L := L) (n := 1) hM
    rw [one_mul] at h3
    exact h2.trans h3
  have h4 : ((L + 1) * (1 + M)) ^ d ≤ L ^ d * (2 * (1 + M)) ^ d := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    nlinarith
  calc (L ^ d)⁻¹ * ((ms d L M).card : ℝ) ≤ (L ^ d)⁻¹ * (L ^ d * (2 * (1 + M)) ^ d) := by
        gcongr; exact h1.trans h4
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The norm of the cut-off point mass. -/
theorem norm_sq_dl (S : Finset (Mode d)) (z : Torus d L) :
    ‖dl S z‖ ^ 2 = (L ^ d)⁻¹ * (S.card : ℝ) := by
  have hL : 0 < L := Fact.out
  have h1 : ∀ k : Mode d, ‖planeWave1 L k z‖ ^ 2 = (L ^ d)⁻¹ := by
    intro k
    rw [planeWave1, norm_mul, norm_prod, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)]
    have h2 : ∀ i, ‖AddCircle.fourier (k i) (z i)‖ = 1 := fun i => Circle.norm_coe _
    rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_const_one, mul_one, ← Real.rpow_natCast,
      ← Real.rpow_mul hL.le]
    have h3 : -(d : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(d : ℝ) := by push_cast; ring
    rw [h3, Real.rpow_neg hL.le, Real.rpow_natCast]
  have h4 : ((‖dl S z‖ ^ 2 : ℝ) : ℂ) = (((L ^ d)⁻¹ * (S.card : ℝ) : ℝ) : ℂ) := by
    have h5 := @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (dl S z)
    push_cast at h5 ⊢
    refine h5.symm.trans ?_
    rw [dl, orthonormal_pw.inner_sum]
    have h6 : ∀ k ∈ S, conj (conj (planeWave1 L k z)) * conj (planeWave1 L k z) =
        (((L ^ d)⁻¹ : ℝ) : ℂ) := fun k _ => by
      rw [Complex.conj_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    rw [Finset.sum_congr rfl h6, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  exact_mod_cast h4

/-- The part of a function above the cutoff. -/
theorem norm_sub_cutP_le {M : ℝ} (hM : 0 < M) {ψ : L2 d L (n + 1)}
    {D : Fin (n + 1) → Fin d → L2 d L (n + 1)} (hD : IsMomentum ψ D) :
    ‖ψ - cutP (ms d L M) ψ‖ ^ 2 ≤ (M ^ 2)⁻¹ * ∑ i, ‖D 0 i‖ ^ 2 := by
  have h1 := C.hasSum_norm_coeff_sq (ψ - cutP (ms d L M) ψ)
  have h2 : HasSum (fun K => (M ^ 2)⁻¹ * ∑ i, ‖coeff (D 0 i) K‖ ^ 2)
      ((M ^ 2)⁻¹ * ∑ i, ‖D 0 i‖ ^ 2) :=
    (hasSum_sum fun i _ => C.hasSum_norm_coeff_sq (D 0 i)).mul_left _
  refine hasSum_le (fun K => ?_) h1 h2
  have h3 : ∑ i, ‖coeff (D 0 i) K‖ ^ 2 = ‖momentum L (K 0)‖ ^ 2 * ‖coeff ψ K‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hD, norm_mul, mul_pow, Complex.norm_real]
  rw [h3, A.coeff_eq_inner, inner_sub_right, inner_cutP, ← A.coeff_eq_inner]
  split_ifs with hK
  · rw [sub_self, norm_zero, zero_pow two_ne_zero]
    positivity
  · rw [sub_zero]
    have h4 : M < ‖momentum L (K 0)‖ := not_le.1 fun h => hK (mem_ms.2 h)
    have h5 : 1 ≤ (M ^ 2)⁻¹ * ‖momentum L (K 0)‖ ^ 2 := by
      rw [inv_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hM.le h4.le 2
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) h5

/-- By antisymmetry the kinetic energy is carried equally by all particles. -/
theorem sum_norm_D {ψ : sector d L (n + 1)} {D : Fin (n + 1) → Fin d → L2 d L (n + 1)}
    (hD : IsMomentum (ψ : L2 d L (n + 1)) D) :
    ((n : ℝ) + 1) * ∑ i, ‖D 0 i‖ ^ 2 = ∑ j, ∑ i, ‖D j i‖ ^ 2 := by
  have h : ∀ j i, ‖D j i‖ ^ 2 = ‖D 0 i‖ ^ 2 := by
    intro j i
    set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j with hσ
    have h1 := (C.hasSum_norm_coeff_sq (D j i)).tsum_eq
    have h2 := (C.hasSum_norm_coeff_sq (D 0 i)).tsum_eq
    rw [← h1, ← h2, ← (Equiv.arrowCongr σ (Equiv.refl (Mode d))).tsum_eq
      fun K => ‖coeff (D j i) K‖ ^ 2]
    refine tsum_congr fun K => ?_
    have e : (Equiv.arrowCongr σ (Equiv.refl (Mode d))) K = K ∘ σ := by
      funext l
      simp [Equiv.arrowCongr, hσ]
    have e2 : (K ∘ σ) j = K 0 := by simp [hσ]
    have e3 : ‖(((Equiv.Perm.sign σ : ℤ) : ℂ))‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h3 | h3 <;> simp [h3]
    rw [e, hD, hD, e2, (C.mem_sector_iff_coeff _).1 ψ.2 σ K, norm_mul, norm_mul, norm_mul, e3,
      one_mul]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => h j i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The density estimate.** -/
theorem nw_le_density (hL : 1 ≤ L) {w : Torus d L → ℝ} (hw : BW w) (h0 : ∀ x, 0 ≤ w x) {H : ℝ}
    (hH : ∀ x, w x ≤ H) {M : ℝ} (hM : 0 < M) {ψ : sector d L (n + 1)}
    {D : Fin (n + 1) → Fin d → L2 d L (n + 1)} (hD : IsMomentum (ψ : L2 d L (n + 1)) D) :
    nw w (ψ : L2 d L (n + 1)) ≤ 2 * (2 * (1 + M)) ^ d * (∫ x, w x) * ‖ψ‖ ^ 2 +
      2 * H * (M ^ 2)⁻¹ * ∑ j, ∑ i, ‖D j i‖ ^ 2 := by
  have hH0 : 0 ≤ H := (h0 0).trans (hH 0)
  set S := ms d L M
  have e : (ψ : L2 d L (n + 1)) = cutP S (ψ : L2 d L (n + 1)) +
      ((ψ : L2 d L (n + 1)) - cutP S (ψ : L2 d L (n + 1))) := (add_sub_cancel _ _).symm
  have h1 := nw_add_le hw h0 (cutP S (ψ : L2 d L (n + 1)))
    ((ψ : L2 d L (n + 1)) - cutP S (ψ : L2 d L (n + 1)))
  rw [← e] at h1
  have h2 : nw w (cutP S (ψ : L2 d L (n + 1))) ≤
      (2 * (1 + M)) ^ d * (∫ x, w x) * ‖ψ‖ ^ 2 := by
    rw [← nS_single_succ hw, nS]
    have h3 : ∀ z, w z * ‖annihilation (dl S z) (lp.single 2 (n + 1) ψ : Fock d L)‖ ^ 2 ≤
        w z * ((2 * (1 + M)) ^ d * ‖ψ‖ ^ 2) := by
      intro z
      refine mul_le_mul_of_nonneg_left ?_ (h0 z)
      rw [annihilation_single_succ, norm_single]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_annS_le _ _) 2).trans ?_
      rw [mul_pow, norm_sq_dl]
      exact mul_le_mul_of_nonneg_right (card_ms_le hL hM.le) (sq_nonneg _)
    refine (integral_mono (integrable_nS hw S _) (hw.integrable.mul_const _) h3).trans
      (le_of_eq ?_)
    rw [integral_mul_const]
    ring
  have h4 : nw w ((ψ : L2 d L (n + 1)) - cutP S (ψ : L2 d L (n + 1))) ≤
      H * (M ^ 2)⁻¹ * ∑ j, ∑ i, ‖D j i‖ ^ 2 := by
    refine (nw_le_const hw hH _).trans ?_
    rw [← sum_norm_D hD]
    have h5 := norm_sub_cutP_le hM hD
    calc H * (((n : ℝ) + 1) * ‖(ψ : L2 d L (n + 1)) - cutP S (ψ : L2 d L (n + 1))‖ ^ 2)
        ≤ H * (((n : ℝ) + 1) * ((M ^ 2)⁻¹ * ∑ i, ‖D 0 i‖ ^ 2)) := by gcongr
      _ = _ := by ring
  linarith

end NYMomentum.K

end
