module

public import NYMomentum.Lib.H.ExpSum
public import NYMomentum.Lib.H.Mollify
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Functions with finitely many modes

The continuous representative of an `L²` function whose modes lie below the cutoff `M`, the
number of these modes, its modulus of continuity, and its pullbacks as exponential sums.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n N : ℕ}

/-- The modes below the cutoff as a finite set. -/
@[expose] noncomputable def modes (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) (M : ℝ) :
    Finset (Fin n → Mode d) := (finite_modeSet (L := L) (n := n) (d := d) M).toFinset

theorem mem_modes {M : ℝ} {K : Fin n → Mode d} : K ∈ modes d L n M ↔ K ∈ modeSet L n M := by
  simp [modes]

/-- The trigonometric polynomial of `u` below the cutoff. -/
@[expose] noncomputable def trg (M : ℝ) (u : L2 d L n) (X : Config d L n) : ℂ :=
  ∑ K ∈ modes d L n M, coeff u K * planeWave L K X

theorem continuous_trg (M : ℝ) (u : L2 d L n) : Continuous (trg M u) := by
  unfold trg
  exact continuous_finsetSum _ fun K _ => continuous_const.mul (pwC L K).continuous

/-- `trg M u` represents `u` if `u` has no modes above the cutoff. -/
theorem ae_eq_trg {M : ℝ} {u : L2 d L n} (h : ∀ K ∉ modeSet L n M, coeff u K = 0) :
    (u : Config d L n → ℂ) =ᵐ[volume] trg M u := by
  set T : C(Config d L n, ℂ) →L[ℂ] L2 d L n :=
    ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (Config d L n)) ℂ with hT
  have hbasis : ∀ K, T (pwC L K) = C.planeBasis d L n K := by
    intro K
    refine Lp.ext ?_
    refine (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (pwC L K)).trans ?_
    exact (C.coeFn_planeBasis K).symm
  set F : C(Config d L n, ℂ) := ∑ K ∈ modes d L n M, coeff u K • pwC L K with hF
  have h1 : T F = u := by
    have h4 := (C.planeBasis d L n).hasSum_repr u
    simp only [C.repr_planeBasis] at h4
    have h5 : HasSum (fun K => coeff u K • C.planeBasis d L n K)
        (∑ K ∈ modes d L n M, coeff u K • C.planeBasis d L n K) :=
      hasSum_sum_of_ne_finset_zero fun K hK => by
        rw [h K (fun h' => hK (mem_modes.2 h')), zero_smul]
    rw [hF, map_sum]
    simp only [map_smul, hbasis]
    exact h5.unique h4
  have h2 : (T F : Config d L n → ℂ) =ᵐ[volume] F :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume F
  rw [h1] at h2
  refine h2.trans (Eventually.of_forall fun X => ?_)
  rw [hF, _root_.sum_apply]
  rfl

/-- The coefficient sum. -/
@[expose] noncomputable def csum (M : ℝ) (u : L2 d L n) : ℝ :=
  pwc d L n * ∑ K ∈ modes d L n M, ‖coeff u K‖

theorem csum_nonneg (M : ℝ) (u : L2 d L n) : 0 ≤ csum M u :=
  mul_nonneg pwc_pos.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem norm_trg_le (M : ℝ) (u : L2 d L n) (X : Config d L n) : ‖trg M u X‖ ≤ csum M u := by
  unfold trg csum
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun K _ => ?_
  rw [norm_mul, norm_planeWave, mul_comm]

omit [Fact (0 < L)] in
theorem abs_momentum_le {M : ℝ} {K : Fin n → Mode d} (hK : K ∈ modeSet L n M) (j : Fin n)
    (i : Fin d) : |momentum L (K j) i| ≤ M :=
  (PiLp.norm_apply_le (momentum L (K j)) i).trans (hK j)

/-- Shifts by a small real vector change a trigonometric polynomial by little. -/
theorem norm_trg_shift_le {M b : ℝ} (hM : 0 ≤ M) (u : L2 d L n) (X : Config d L n)
    (y : Fin n → Fin d → ℝ) (hy : ∀ j i, |y j i| ≤ b) :
    ‖trg M u (X - D.cover d L n y) - trg M u X‖ ≤ csum M u * (n * d * (M * b)) := by
  have hneg : X - D.cover d L n y = X + D.cover d L n (-y) := by
    rw [sub_eq_add_neg]; congr 1
  unfold trg csum
  rw [hneg, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun K hK => ?_
  have hK' := mem_modes.1 hK
  rw [planeWave_add_cover]
  have e : ∑ j, ∑ i, Complex.I * (momentum L (K j) i : ℂ) * ((-y) j i : ℂ) =
      Complex.I * ((∑ j, ∑ i, -(momentum L (K j) i * y j i) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply]; push_cast; ring
  rw [e]
  have h1 : ‖Complex.exp (Complex.I * ((∑ j, ∑ i, -(momentum L (K j) i * y j i) : ℝ) : ℂ)) - 1‖ ≤
      n * d * (M * b) := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    calc ‖∑ j, ∑ i, -(momentum L (K j) i * y j i)‖ ≤ ∑ _j : Fin n, ∑ _i : Fin d, M * b := by
          refine norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun i _ => ?_
          rw [norm_neg, norm_mul]
          exact mul_le_mul (abs_momentum_le hK' j i) (hy j i) (norm_nonneg _) hM
      _ = n * d * (M * b) := by simp; ring
  have e2 (w : ℂ) : coeff u K * (planeWave L K X * w) - coeff u K * planeWave L K X =
      coeff u K * planeWave L K X * (w - 1) := by ring
  rw [e2, norm_mul, norm_mul, norm_planeWave, mul_comm ‖coeff u K‖]
  exact mul_le_mul_of_nonneg_left h1 (mul_nonneg pwc_pos.le (norm_nonneg _))

/-- Real coordinates on the product of `N` tori. -/
@[expose] def unfl (y : EuclideanSpace ℝ (Fin (N * d))) (k : Fin N) (i : Fin d) : ℝ :=
  y (finProdFinEquiv (k, i))

/-- The covering of the configurations by Euclidean space. -/
@[expose] def cov (d : ℕ) (L : ℝ) (N : ℕ) (y : EuclideanSpace ℝ (Fin (N * d))) : Config d L N :=
  D.cover d L N (unfl y)

/-- The exponent of a plane wave pulled back along a relabelling. -/
@[expose] noncomputable def expo (L : ℝ) (ι : Fin n → Fin N) (K : Fin n → Mode d) :
    EuclideanSpace ℂ (Fin (N * d)) →L[ℂ] ℂ :=
  ∑ j, ∑ i, (Complex.I * (momentum L (K j) i : ℂ)) •
    EuclideanSpace.proj (𝕜 := ℂ) (finProdFinEquiv (ι j, i))

omit [Fact (0 < L)] in
theorem expo_apply (ι : Fin n → Fin N) (K : Fin n → Mode d) (z : EuclideanSpace ℂ (Fin (N * d))) :
    expo L ι K z = ∑ j, ∑ i, Complex.I * (momentum L (K j) i : ℂ) * z (finProdFinEquiv (ι j, i)) := by
  simp [expo, _root_.sum_apply]

/-- Pullbacks of trigonometric polynomials are exponential sums. -/
theorem exists_expSum_trg {M : ℝ} (hM : 0 ≤ M) (u : L2 d L n) (ι : Fin n → Fin N) :
    ∃ B : EuclideanSpace ℂ (Fin (N * d)) → ℂ, ExpSum (n * d * M) (csum M u) B ∧
      ∀ y, B (realPt y) = trg M u (cov d L N y ∘ ι) := by
  classical
  refine ⟨fun z => ∑ K : modes d L n M, ((pwc d L n : ℂ) * coeff u K) * Complex.exp (expo L ι K z),
    ⟨modes d L n M, inferInstance, fun K => (pwc d L n : ℂ) * coeff u K, fun K => expo L ι K,
      fun K z => ?_, fun K y => ?_, ?_, fun z => rfl⟩, fun y => ?_⟩
  · have hK := mem_modes.1 K.2
    rw [expo_apply, Complex.re_sum]
    calc _ ≤ ∑ _j : Fin n, ∑ _i : Fin d, M * imn z := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Complex.re_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : (Complex.I * (momentum L (K.1 j) i : ℂ) * z (finProdFinEquiv (ι j, i))).re =
              -(momentum L (K.1 j) i * (z (finProdFinEquiv (ι j, i))).im) := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [h1]
          refine (neg_le_abs _).trans ?_
          rw [abs_mul]
          refine mul_le_mul (abs_momentum_le hK j i) ?_ (abs_nonneg _) hM
          exact Finset.single_le_sum (f := fun a => |(z a).im|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ _)
      _ = n * d * M * imn z := by simp; ring
  · have hK := mem_modes.1 K.2
    rw [expo_apply]
    calc _ ≤ ∑ _j : Fin n, ∑ _i : Fin d, M * ‖y‖ := by
          refine norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun i _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
          refine mul_le_mul ?_ ?_ (norm_nonneg _) hM
          · rw [Complex.norm_real]; exact abs_momentum_le hK j i
          · change ‖((y (finProdFinEquiv (ι j, i)) : ℝ) : ℂ)‖ ≤ _
            rw [Complex.norm_real]
            exact PiLp.norm_apply_le y _
      _ = n * d * M * ‖y‖ := by simp; ring
  · unfold csum
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (modes d L n M)]
    refine le_of_eq (Finset.sum_congr rfl fun K _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg pwc_pos.le]
  · dsimp only
    unfold trg
    rw [← Finset.sum_coe_sort (modes d L n M)]
    refine Finset.sum_congr rfl fun K _ => ?_
    have h1 : cov d L N y ∘ ι = D.cover d L n (fun j i => unfl y (ι j) i) := rfl
    rw [h1, D.planeWave_cover, expo_apply]
    change _ = coeff u K * ((pwc d L n : ℂ) * _)
    rw [← mul_assoc, mul_comm (coeff u K)]
    rfl

/-- The number of modes below the cutoff grows polynomially. -/
theorem card_modes_le {M : ℝ} (hM : 0 ≤ M) :
    ((modes d L n M).card : ℝ) ≤ ((L + 1) * (1 + M)) ^ (n * d) := by
  classical
  have hL : 0 < L := Fact.out
  set r : ℕ := ⌊M * L / (2 * Real.pi)⌋₊ with hr
  have hsub : modes d L n M ⊆ Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin d =>
      Finset.Icc (-(r : ℤ)) r := by
    intro K hK
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
    intro j i
    have h1 := abs_momentum_le (mem_modes.1 hK) j i
    have h2 : momentum L (K j) i = 2 * Real.pi / L * (K j i : ℝ) := rfl
    rw [h2, abs_mul, abs_of_pos (by positivity)] at h1
    have h3 : |(K j i : ℝ)| ≤ M * L / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      calc |(K j i : ℝ)| * (2 * Real.pi) = 2 * Real.pi / L * |(K j i : ℝ)| * L := by field_simp
        _ ≤ M * L := by gcongr
    have h4 : ((K j i).natAbs : ℝ) = |(K j i : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h5 : (K j i).natAbs ≤ r := Nat.le_floor (by rw [h4]; exact h3)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h5
  have h6 := Finset.card_le_card hsub
  rw [Fintype.card_piFinset_const, Fintype.card_piFinset_const, Int.card_Icc] at h6
  have h7 : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  rw [h7, ← pow_mul, mul_comm d n] at h6
  have h8 : ((2 * r + 1 : ℕ) : ℝ) ≤ (L + 1) * (1 + M) := by
    have h9 : (r : ℝ) ≤ M * L / (2 * Real.pi) := Nat.floor_le (by positivity)
    have h10 : M * L / (2 * Real.pi) ≤ M * L / 2 := by
      gcongr
      linarith [Real.pi_gt_three]
    push_cast
    nlinarith [mul_nonneg hM hL.le]
  calc ((modes d L n M).card : ℝ) ≤ (((2 * r + 1) ^ (n * d) : ℕ) : ℝ) := by exact_mod_cast h6
    _ = ((2 * r + 1 : ℕ) : ℝ) ^ (n * d) := by push_cast; ring
    _ ≤ _ := by gcongr

/-- The coefficient sum in terms of a uniform bound of the coefficients. -/
theorem csum_le {M b : ℝ} (hM : 0 ≤ M) {u : L2 d L n}
    (h : ∀ K ∈ modeSet L n M, ‖coeff u K‖ ≤ b) (hb : 0 ≤ b) :
    csum M u ≤ pwc d L n * (((L + 1) * (1 + M)) ^ (n * d) * b) := by
  unfold csum
  have h0 := (pwc_pos (d := d) (L := L) (n := n)).le
  gcongr
  calc ∑ K ∈ modes d L n M, ‖coeff u K‖ ≤ ∑ _K ∈ modes d L n M, b :=
        Finset.sum_le_sum fun K hK => h K (mem_modes.1 hK)
    _ = (modes d L n M).card * b := by simp
    _ ≤ _ := by gcongr; exact card_modes_le hM

end NYMomentum.H

end
