module

public import NYMomentum.Lib.A.EnergyOperator
public import NYMomentum.Lib.C.PlaneWaveBasis
public import NYMomentum.Lib.C.SectorCoeff
public import NYMomentum.Lib.E.Modes

/-!
# Conservation of total momentum

The pair potential is invariant under common translations of all particles. Hence its matrix elements between
plane waves of different total mode number vanish, and it commutes with the projections onto a fixed total mode.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.L

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

omit [Fact (0 < L)] in
theorem chr_add_mode (k l : Mode d) (y : Torus d L) : E.chr (k + l) y = E.chr k y * E.chr l y := by
  rw [E.chr, E.chr, E.chr, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => AddCircle.fourier_add

omit [Fact (0 < L)] in
theorem chr_sum_mode (K : Fin n → Mode d) (y : Torus d L) :
    E.chr (∑ j, K j) y = ∏ j, E.chr (K j) y := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [E.chr]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chr_add_mode, ih]

/-- A nontrivial character is somewhere different from one. -/
theorem exists_chr_ne_one {k : Mode d} (hk : k ≠ 0) : ∃ y : Torus d L, E.chr k y ≠ 1 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  have hi' : k i ≠ 0 := hi
  refine ⟨Pi.single i ((L / 2 / (k i : ℝ) : ℝ) : AddCircle L), ?_⟩
  rw [E.chr, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
    have h := AddCircle.fourier_add_half_inv_index hi' (Fact.out : 0 < L) 0
    rw [zero_add, AddCircle.fourier_eval_zero] at h
    rw [h]; norm_num
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, AddCircle.fourier_eval_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- Two different characters differ somewhere. -/
theorem exists_chr_ne {k l : Mode d} (h : k ≠ l) : ∃ y : Torus d L, conj (E.chr k y) * E.chr l y ≠ 1 := by
  obtain ⟨y, hy⟩ := exists_chr_ne_one (L := L) (sub_ne_zero.2 h.symm)
  refine ⟨y, fun h1 => hy ?_⟩
  have h2 : E.chr l y = E.chr (l - k) y * E.chr k y := by rw [← chr_add_mode, sub_add_cancel]
  have h3 : conj (E.chr k y) * E.chr k y = 1 := by
    rw [Complex.conj_mul', E.norm_chr]; norm_num
  calc E.chr (l - k) y = E.chr (l - k) y * (conj (E.chr k y) * E.chr k y) := by rw [h3, mul_one]
    _ = conj (E.chr k y) * E.chr l y := by rw [h2]; ring
    _ = 1 := h1

omit [Fact (0 < L)] in
/-- Plane waves under a common translation. -/
theorem planeWave_translate (K : Fin n → Mode d) (X : Config d L n) (y : Torus d L) :
    planeWave L K (X + fun _ => y) = E.chr (∑ j, K j) y * planeWave L K X := by
  rw [planeWave, planeWave, chr_sum_mode, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [E.chr, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Pi.add_apply, AddCircle.fourier_apply, AddCircle.fourier_apply,
    AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, mul_comm]

theorem pairPotential_translate (W : Interaction d R) (X : Config d L n) (y : Torus d L) :
    pairPotential W (X + fun _ => y) = pairPotential W X := by
  unfold pairPotential
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

/-- Matrix elements of the pair potential between different total modes vanish. -/
theorem coeff_mulPot_planeBasis (W : Interaction d R) (s : ℝ) {K K' : Fin n → Mode d}
    (h : ∑ j, K' j ≠ ∑ j, K j) : coeff (A.mulPot W s (C.planeBasis d L n K)) K' = 0 := by
  obtain ⟨y, hy⟩ := exists_chr_ne (L := L) h
  set F : Config d L n → ℂ := fun X =>
    conj (planeWave L K' X) * ((s * pairPotential W X : ℝ) : ℂ) * planeWave L K X with hF
  have h1 : coeff (A.mulPot W s (C.planeBasis d L n K)) K' = ∫ X, F X := by
    rw [← A.integral_pot_eq_coeff]
    refine integral_congr_ae ?_
    filter_upwards [C.coeFn_planeBasis (L := L) K] with X hX
    rw [hX]
  have h2 (X : Config d L n) : F (X + fun _ => y) =
      conj (E.chr (∑ j, K' j) y) * E.chr (∑ j, K j) y * F X := by
    simp only [hF]
    rw [planeWave_translate, planeWave_translate, pairPotential_translate, map_mul]
    ring
  have h3 : ∫ X, F X = conj (E.chr (∑ j, K' j) y) * E.chr (∑ j, K j) y * ∫ X, F X := by
    have hmp : MeasurePreserving (fun X : Config d L n => fun j => X j + y) :=
      volume_preserving_pi fun _ => measurePreserving_add_right (volume : Measure (Torus d L)) y
    have he : MeasurableEmbedding (fun X : Config d L n => fun j => X j + y) :=
      (MeasurableEquiv.addRight (fun _ => y : Config d L n)).measurableEmbedding
    rw [← integral_const_mul]
    exact (hmp.integral_comp he F).symm.trans (integral_congr_ae (Eventually.of_forall h2))
  rw [h1]
  by_contra h4
  exact hy (mul_right_cancel₀ h4 (by rw [one_mul]; exact h3.symm))

/-- Parseval's identity for the coefficients. -/
theorem inner_eq_tsum_coeff (f g : L2 d L n) :
    ⟪f, g⟫_ℂ = ∑' K, conj (coeff f K) * coeff g K := by
  rw [← (C.planeBasis d L n).tsum_inner_mul_inner f g]
  refine tsum_congr fun K => ?_
  rw [C.inner_planeBasis, ← inner_conj_symm, C.inner_planeBasis]

/-- The coefficients of `V g` in a total mode depend only on those of `g` in the same total mode. -/
theorem coeff_mulPot_eq_zero (W : Interaction d R) (s : ℝ) {g : L2 d L n} {K : Fin n → Mode d}
    (h : ∀ K', ∑ j, K' j = ∑ j, K j → coeff g K' = 0) : coeff (A.mulPot W s g) K = 0 := by
  have h1 : coeff (A.mulPot W s g) K = ⟪A.mulPot W s (C.planeBasis d L n K), g⟫_ℂ := by
    rw [← C.inner_planeBasis, ← ContinuousLinearMap.adjoint_inner_left,
      (A.isSelfAdjoint_mulPot W s).adjoint_eq]
  rw [h1, inner_eq_tsum_coeff]
  refine (tsum_congr fun K' => ?_).trans tsum_zero
  by_cases h2 : ∑ j, K' j = ∑ j, K j
  · rw [h K' h2, mul_zero]
  · rw [coeff_mulPot_planeBasis W s h2, map_zero, zero_mul]

/-- The projection onto the total mode `Q`. -/
theorem exists_cut (g : sector d L n) (Q : Mode d) : ∃ f : sector d L n,
    ∀ K, coeff (f : L2 d L n) K = open Classical in if ∑ j, K j = Q then coeff (g : L2 d L n) K else 0 := by
  classical
  obtain ⟨f, hf⟩ := C.exists_coeff_eq (d := d) (L := L) (n := n)
    (c := fun K => if ∑ j, K j = Q then coeff (g : L2 d L n) K else 0)
    ((C.hasSum_norm_coeff_sq (g : L2 d L n)).summable.of_nonneg_of_le (fun K => by positivity)
      fun K => by split_ifs <;> simp)
  refine ⟨⟨f, (C.mem_sector_iff_coeff f).2 fun σ K => ?_⟩, fun K => (hf K).trans (by congr)⟩
  rw [hf, hf, show ∑ j, (K ∘ σ) j = ∑ j, K j from Equiv.sum_comp σ K]
  split_ifs
  · exact (C.mem_sector_iff_coeff _).1 g.2 σ K
  · rw [mul_zero]

omit [Fact (0 < L)] in
theorem momentum_sum (K : Fin n → Mode d) : ∑ j, momentum L (K j) = momentum L (∑ j, K j) := by
  ext i
  simp [momentum, Finset.mul_sum]

end NYMomentum.L

end
