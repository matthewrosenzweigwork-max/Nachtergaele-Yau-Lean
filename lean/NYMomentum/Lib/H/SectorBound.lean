module

public import NYMomentum.Lib.H.Pure
public import NYMomentum.Defs.DensityMatrixProb

/-!
# The tail of a state with at least two particles

(eq:sector) If `Tr(Γ 1_{𝒩 ≥ 2}) > 0`, then there are a sector `n ≥ 2`, a unit vector `ψ` in it and
`λ > 0` such that `λ ‖Q_M e^{-itH_n} ψ‖² ≤ R_t(M)` for all `t` and `M`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- A sector with `n ≥ 2` which carries part of the state. -/
theorem exists_single_ne_zero (Γ : DensityMatrix d L) (h2 : 0 < Γ.prob {n | 2 ≤ n}) :
    ∃ n, 2 ≤ n ∧ ∃ χ : sector d L n, Γ.op (lp.single 2 n χ) ≠ 0 := by
  by_contra! hcon
  have h0 : Γ.op ∘L sectorProj d L {n | 2 ≤ n} = 0 := by
    ext1 Ψ
    have hs := (lp.hasSum_single (by simp) (sectorProj d L {n | 2 ≤ n} Ψ)).mapL Γ.op
    have hz : (fun m => Γ.op (lp.single 2 m (sectorProj d L {n | 2 ≤ n} Ψ m))) = 0 := by
      funext m
      by_cases hm : 2 ≤ m
      · exact hcon m hm _
      · rw [A.sectorProj_apply_of_notMem (S := {n | 2 ≤ n}) hm]
        simp
    rw [hz] at hs
    exact hs.unique hasSum_zero
  rw [DensityMatrix.prob, h0] at h2
  simp at h2

/-- A rank one lower bound for a positive operator. -/
theorem exists_rankOne_le (Γ : DensityMatrix d L) {χ : sector d L n}
    (h : Γ.op (lp.single 2 n χ) ≠ 0) :
    ∃ ψ : sector d L n, ‖ψ‖ = 1 ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ η : sector d L n,
      lam * ‖⟪ψ, η⟫_ℂ‖ ^ 2 ≤
        (⟪(lp.single 2 n η : Fock d L), Γ.op (lp.single 2 n η)⟫_ℂ).re := by
  obtain ⟨S, hS⟩ := ContinuousLinearMap.isPositive_iff_exists_eq_adjoint_comp_self.1 Γ.pos
  have hq (X Y : Fock d L) : ⟪X, Γ.op Y⟫_ℂ = ⟪S X, S Y⟫_ℂ := by
    rw [hS, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  set X : Fock d L := lp.single 2 n χ with hX
  have hSX : S X ≠ 0 := fun h0 => h (by rw [hS, ContinuousLinearMap.comp_apply, h0, map_zero])
  set φ : sector d L n := Γ.op X n with hφ
  have h1 (η : sector d L n) : ⟪η, φ⟫_ℂ = ⟪S (lp.single 2 n η), S X⟫_ℂ := by
    rw [← hq, B.inner_single]
  have hφ0 : φ ≠ 0 := by
    intro h0
    have h2 := h1 χ
    rw [h0, inner_zero_right, ← hX] at h2
    exact hSX (inner_self_eq_zero.1 h2.symm)
  have hn : 0 < ‖φ‖ := norm_pos_iff.2 hφ0
  have hk : 0 < ‖S X‖ := norm_pos_iff.2 hSX
  refine ⟨((‖φ‖⁻¹ : ℝ) : ℂ) • φ, ?_, ‖φ‖ ^ 2 / ‖S X‖ ^ 2, by positivity, fun η => ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · have h3 : ‖⟪φ, η⟫_ℂ‖ ≤ ‖S (lp.single 2 n η)‖ * ‖S X‖ := by
      rw [norm_inner_symm, h1]; exact norm_inner_le_norm _ _
    have h4 : (⟪(lp.single 2 n η : Fock d L), Γ.op (lp.single 2 n η)⟫_ℂ).re =
        ‖S (lp.single 2 n η)‖ ^ 2 := by
      rw [hq, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h6 : ⟪((‖φ‖⁻¹ : ℝ) : ℂ) • φ, η⟫_ℂ = conj ((‖φ‖⁻¹ : ℝ) : ℂ) * ⟪φ, η⟫_ℂ :=
      _root_.inner_smul_left (𝕜 := ℂ) (E := sector d L n) φ η ((‖φ‖⁻¹ : ℝ) : ℂ)
    rw [h4, h6, norm_mul, RCLike.norm_conj, Complex.norm_real, norm_inv, norm_norm]
    have h5 : ‖φ‖ ^ 2 / ‖S X‖ ^ 2 * (‖φ‖⁻¹ * ‖⟪φ, η⟫_ℂ‖) ^ 2 =
        ‖⟪φ, η⟫_ℂ‖ ^ 2 / ‖S X‖ ^ 2 := by field_simp
    rw [h5, div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2

/-- A rank one lower bound for the compression passes to the occupation numbers. -/
theorem le_ofReal_N (Γ : DensityMatrix d L) {ψ : sector d L n} {lam : ℝ} (hl : 0 ≤ lam)
    (h : ∀ η : sector d L n, lam * ‖⟪ψ, η⟫_ℂ‖ ^ 2 ≤
        (⟪(lp.single 2 n η : Fock d L), Γ.op (lp.single 2 n η)⟫_ℂ).re) (k : Mode d) :
    ENNReal.ofReal lam * ENNReal.ofReal
        (⟪(lp.single 2 n ψ : Fock d L), occupation L k (lp.single 2 n ψ)⟫_ℂ).re ≤
      ENNReal.ofReal (Γ.N k) := by
  have ht : Γ.op.positiveTrace ≠ ∞ := by rw [Γ.trace_one]; exact ENNReal.one_ne_top
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Fock d L)
  rw [B.ofReal_N_eq]
  refine le_trans ?_ (_root_.le_tsum _ n)
  rw [B.ofReal_trace_comp_occupation (B.compress_isPositive Γ.pos n)
    (B.compress_positiveTrace_ne_top Γ.pos ht n) k b, B.re_inner_occupation,
    ← B.tsum_ofReal_norm_inner_sq b, ← ENNReal.tsum_mul_left]
  refine _root_.tsum_le_tsum fun i => ?_
  rw [B.inner_compress, ← ENNReal.ofReal_mul hl]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := h ((annihilation (B.pw L k)).adjoint (b i) n)
  rw [B.inner_single, ← B.inner_single ψ] at h1
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact h1

/-- (eq:sector), first inequality. -/
theorem exists_sector_bound (Γ : DensityMatrix d L) (h2 : 0 < Γ.prob {n | 2 ≤ n}) :
    ∃ n, 2 ≤ n ∧ ∃ ψ : sector d L n, ‖ψ‖ = 1 ∧ ∃ lam : ℝ, 0 < lam ∧
      ∀ (W : Interaction d R) (t M : ℝ),
        ENNReal.ofReal lam * highMass (sectorPropagator W n t ψ : L2 d L n) M ≤
          (Γ.evolve W t).tail M := by
  obtain ⟨n, hn, χ, hχ⟩ := exists_single_ne_zero Γ h2
  obtain ⟨ψ, hψ, lam, hl, h⟩ := exists_rankOne_le Γ hχ
  have hL : 0 < (L ^ d)⁻¹ := inv_pos.2 (pow_pos Fact.out _)
  refine ⟨n, hn, ψ, hψ, (L ^ d)⁻¹ * lam, by positivity, fun W t M => ?_⟩
  have h3 (η : sector d L n) : lam * ‖⟪sectorPropagator W n t ψ, η⟫_ℂ‖ ^ 2 ≤
      (⟪(lp.single 2 n η : Fock d L), (Γ.evolve W t).op (lp.single 2 n η)⟫_ℂ).re := by
    have h4 := h (sectorPropagator W n (-t) η)
    have h5 : ⟪ψ, sectorPropagator W n (-t) η⟫_ℂ = ⟪sectorPropagator W n t ψ, η⟫_ℂ := by
      have h6 := ContinuousLinearMap.adjoint_inner_right (propagator W t)
        (lp.single 2 n ψ : Fock d L) (lp.single 2 n η)
      rw [A.adjoint_propagator, propagator_single, propagator_single, B.inner_single,
        B.inner_single, lp.single_apply_self, lp.single_apply_self] at h6
      exact h6
    rw [h5, ← propagator_single] at h4
    refine h4.trans (le_of_eq (congrArg Complex.re ?_))
    have h8 := ContinuousLinearMap.adjoint_inner_right (propagator (L := L) W (-t))
      (lp.single 2 n η) (Γ.op (propagator W (-t) (lp.single 2 n η)))
    rw [A.adjoint_propagator, neg_neg] at h8
    exact h8.symm
  rw [ENNReal.ofReal_mul hL.le, mul_assoc, DensityMatrix.tail]
  gcongr
  refine le_trans (mul_le_mul_right (highMass_le_tail _ M) _) ?_
  rw [← ENNReal.tsum_mul_left]
  exact _root_.tsum_le_tsum fun k => le_ofReal_N _ hl.le h3 k

omit [Fact (0 < L)] in
/-- (eq:sector), second inequality. -/
theorem tail_le_M [Fact (0 < L)] (Γ : DensityMatrix d L) {a : ℝ} (ha : 0 ≤ a) (M : ℝ) :
    Γ.tail M ≤ ENNReal.ofReal (Real.exp (-(a * M))) * Γ.M a := by
  rw [DensityMatrix.tail, DensityMatrix.M, mul_left_comm]
  gcongr
  rw [← ENNReal.tsum_mul_left]
  refine le_trans (_root_.tsum_le_tsum fun k => ?_) (_root_.tsum_comp_le_tsum_of_injective
    (Subtype.val_injective (p := fun k : Mode d => M < ‖momentum L k‖)) _)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
  nlinarith [k.2]

end NYMomentum.H

end
