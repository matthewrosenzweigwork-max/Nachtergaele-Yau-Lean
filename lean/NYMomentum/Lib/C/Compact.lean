module

public import NYMomentum.Lib.C.FormOperator
public import Mathlib.Data.Pi.Interval
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal

/-!
# Rellich's theorem on the torus

The inclusion of `H¹` into `L²` is compact: with the compact Fourier multiplier
`T = (1 + ∑ p²)⁻¹` one has `ψ = T ψ + ∑ (T P_{j,i}) (P_{j,i} ψ)`, and `T P_{j,i}` is compact too.
Hence the operator of the local form has compact resolvent.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- Bounded functions of the momenta are Fourier multipliers; they are compact when they vanish at
infinity. -/
theorem exists_multiplier (c : (Fin n → Mode d) → ℂ) {C : ℝ} (hC : ∀ K, ‖c K‖ ≤ C) :
    ∃ T : L2 d L n →L[ℂ] L2 d L n, (∀ f K, coeff (T f) K = c K * coeff f K) ∧
      (Tendsto c cofinite (𝓝 0) → IsCompactOperator T) := by
  let m : lp (fun _ : Fin n → Mode d => ℂ) ∞ :=
    ⟨c, memℓp_infty ⟨C, by rintro _ ⟨K, rfl⟩; exact hC K⟩⟩
  refine ⟨(planeBasis d L n).diagonal m, fun f K => ?_, fun h => ?_⟩
  · rw [← repr_planeBasis, HilbertBasis.repr_diagonal, repr_planeBasis]; rfl
  · exact ((planeBasis d L n).isCompactOperator_diagonal_iff m).2 h

/-- The total squared momentum. -/
@[expose] noncomputable def sqMom (L : ℝ) (K : Fin n → Mode d) : ℝ :=
  ∑ j, ∑ i, ((momentum L (K j)).ofLp i) ^ 2

omit [Fact (0 < L)] in
theorem sqMom_nonneg (K : Fin n → Mode d) : 0 ≤ sqMom L K := by unfold sqMom; positivity

omit [Fact (0 < L)] in
theorem sq_le_sqMom (K : Fin n → Mode d) (j : Fin n) (i : Fin d) :
    ((momentum L (K j)).ofLp i) ^ 2 ≤ sqMom L K :=
  (Finset.single_le_sum (f := fun i => ((momentum L (K j)).ofLp i) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
  (Finset.single_le_sum (f := fun j => ∑ i, ((momentum L (K j)).ofLp i) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- Only finitely many momentum configurations have bounded total squared momentum. -/
theorem finite_sqMom_le (B : ℝ) : {K : Fin n → Mode d | sqMom L K ≤ B}.Finite := by
  have hL : (0 : ℝ) < L := Fact.out
  have hc : 0 < 2 * Real.pi / L := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (√B / (2 * Real.pi / L))
  refine (Set.finite_Icc (fun _ _ => -(N : ℤ) : Fin n → Fin d → ℤ) (fun _ _ => (N : ℤ))).subset fun K hK => ?_
  have h (j : Fin n) (i : Fin d) : |K j i| ≤ (N : ℤ) := by
    have h1 := (sq_le_sqMom (L := L) K j i).trans hK
    have h2 : |(momentum L (K j)).ofLp i| ≤ √B := Real.abs_le_sqrt h1
    have h3 : |(momentum L (K j)).ofLp i| = 2 * Real.pi / L * |(K j i : ℝ)| := by
      change |2 * Real.pi / L * (K j i : ℝ)| = _
      rw [abs_mul, abs_of_pos hc]
    rw [h3] at h2
    have h4 : |(K j i : ℝ)| ≤ N := by
      refine le_trans ?_ hN
      rw [le_div_iff₀ hc]; linarith
    exact_mod_cast h4
  exact ⟨fun j i => (abs_le.1 (h j i)).1, fun j i => (abs_le.1 (h j i)).2⟩

/-- `(1 + ∑ p²)⁻¹` vanishes at infinity. -/
theorem tendsto_inv_sqMom :
    Tendsto (fun K : Fin n → Mode d => (1 + sqMom L K)⁻¹) cofinite (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop.2 fun B => ?_)
  refine (finite_sqMom_le (d := d) (L := L) (n := n) B).subset fun K hK => ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hK ⊢
  linarith

/-- **Rellich's theorem**: the inclusion of `H¹` into the sector is compact. -/
theorem isCompactOperator_inclH1 : IsCompactOperator (inclH1 d L n) := by
  have hpos (K : Fin n → Mode d) : 0 < 1 + sqMom L K := by linarith [sqMom_nonneg (L := L) K]
  have hle (K : Fin n → Mode d) : (1 + sqMom L K)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [sqMom_nonneg (L := L) K])
  let c (K : Fin n → Mode d) : ℂ := ((1 + sqMom L K)⁻¹ : ℝ)
  let e (j : Fin n) (i : Fin d) (K : Fin n → Mode d) : ℂ :=
    (((momentum L (K j)).ofLp i * (1 + sqMom L K)⁻¹ : ℝ) : ℂ)
  have he (j : Fin n) (i : Fin d) (K : Fin n → Mode d) : ‖e j i K‖ ^ 2 ≤ (1 + sqMom L K)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    calc _ ≤ (1 + sqMom L K) * ((1 + sqMom L K)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [sq_le_sqMom (L := L) K j i]) (sq_nonneg _)
      _ = _ := by have := (hpos K).ne'; field_simp
  obtain ⟨T, hT, hTc⟩ := exists_multiplier (L := L) c (C := 1) fun K => by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hpos K).le)]; exact hle K
  choose S hS hSc using fun (j : Fin n) (i : Fin d) =>
    exists_multiplier (L := L) (e j i) (C := 1) fun K =>
      (sq_le_one_iff₀ (norm_nonneg _)).1 ((he j i K).trans (hle K))
  have h1 : IsCompactOperator T := by
    refine hTc ?_
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_sqMom (d := d) (L := L) (n := n))
    rw [Complex.ofReal_zero] at this
    exact this
  have h2 (j : Fin n) (i : Fin d) : IsCompactOperator (S j i) := by
    refine hSc j i ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := squeeze_zero (fun K => sq_nonneg ‖e j i K‖) (he j i) tendsto_inv_sqMom
    have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
    simpa [Function.comp_def, Real.sqrt_sq] using h4
  have key : ((sector d L n).subtypeL ∘L inclH1 d L n) =
      T ∘L (sector d L n).subtypeL ∘L inclH1 d L n + ∑ j, ∑ i, S j i ∘L momH1 d L n j i := by
    ext1 u
    refine ext_coeff fun K => ?_
    have hsum (F : Fin n → Fin d → L2 d L n) :
        coeff (∑ j, ∑ i, F j i) K = ∑ j, ∑ i, coeff (F j i) K := by
      simp only [← inner_planeBasis, inner_sum]
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, add_apply,
      sum_apply, coeff_add, hsum, hT, hS, isMomentum_momH1 u _ _ K]
    have : (1 : ℂ) = c K + ∑ j, ∑ i, e j i K * ((momentum L (K j)).ofLp i : ℂ) := by
      have h0 := (hpos K).ne'
      have : (1 : ℝ) = (1 + sqMom L K)⁻¹ + ∑ j, ∑ i,
          ((momentum L (K j)).ofLp i * (1 + sqMom L K)⁻¹) * (momentum L (K j)).ofLp i := by
        have h5 : ∑ j, ∑ i, ((momentum L (K j)).ofLp i * (1 + sqMom L K)⁻¹) *
            (momentum L (K j)).ofLp i = sqMom L K * (1 + sqMom L K)⁻¹ := by
          rw [sqMom, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h5]; field_simp
      simp only [c, e]
      exact_mod_cast this
    calc _ = (c K + ∑ j, ∑ i, e j i K * ((momentum L (K j)).ofLp i : ℂ)) *
          coeff (inclH1 d L n u : L2 d L n) K := by rw [← this, one_mul]
      _ = _ := by simp only [add_mul, Finset.sum_mul, mul_assoc]
  have hc : IsCompactOperator ((sector d L n).subtypeL ∘L inclH1 d L n) := by
    rw [key]
    refine IsCompactOperator.add (h1.comp_clm _) ?_
    have : ∑ j, ∑ i, S j i ∘L momH1 d L n j i ∈
        compactOperator (RingHom.id ℂ) (HOne d L n) (L2 d L n) :=
      Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ => (h2 j i).comp_clm _
    exact this
  exact hc.codRestrict (V := sector d L n) (fun u => (inclH1 d L n u).2) isClosed_sector

/-- The operator of the local form has compact resolvent. -/
theorem hasCompactResolvent_formOp (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs)
    (n : ℕ) : (formOp W m n).HasCompactResolvent := by
  obtain ⟨s, hs⟩ := exists_isUnit_shift hβ W m n
  exact ContinuousLinearMap.hasCompactResolvent_closedFormOperator _ _ _ isCompactOperator_inclH1 _ hs

end NYMomentum.C

end
