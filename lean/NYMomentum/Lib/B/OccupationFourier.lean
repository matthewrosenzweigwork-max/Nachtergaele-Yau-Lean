module

public import NYMomentum.Lib.B.CAR
public import NYMomentum.Lib.A.PlaneBasis

/-!
# Occupation numbers in Fourier space

`n_p` multiplies the Fourier coefficient at `K` by the number of `j` with `K j = p`; and
`0 ≤ n_p ≤ 1`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The one-particle plane wave is the product of its one-dimensional factors. -/
theorem planeWave1_eq_prod (k : Mode d) (x : Torus d L) :
    planeWave1 L k x = ∏ i, A.circleWave L (k i) (x i) := by
  have hL : 0 < L := Fact.out
  have hs : (L ^ (-(d : ℝ) / 2) : ℝ) = ∏ _i : Fin d, (√L)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_neg hL.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    ring
  rw [planeWave1, hs]
  simp only [A.circleWave, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Complex.ofReal_prod]

/-- The one-particle plane waves are the vectors of the Hilbert basis `torusBasis`. -/
theorem pw_eq (k : Mode d) : pw L k = A.torusBasis d L k := by
  refine Lp.ext ((memLp_planeWave1 k).coeFn_toLp.trans ?_)
  filter_upwards [A.coeFn_torusBasis (L := L) k] with x hx
  rw [hx, planeWave1_eq_prod]

/-- The plane waves are orthonormal. -/
theorem orthonormal_pw : Orthonormal ℂ (pw (d := d) L) := by
  have h : pw (d := d) L = A.torusBasis d L := funext pw_eq
  rw [h]
  exact (A.torusBasis d L).orthonormal

/-- Plane waves are normalized. -/
theorem norm_pw (k : Mode d) : ‖pw L k‖ = 1 := orthonormal_pw.1 k

/-- Splitting one particle off a plane wave. -/
theorem planeBasis_eq_ins (j : Fin (n + 1)) (K : Fin (n + 1) → Mode d) :
    A.planeBasis d L (n + 1) K = ins j (pw L (K j)) (A.planeBasis d L n (K ∘ j.succAbove)) := by
  refine Lp.ext ?_
  have h1 := (Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_slot (d := d) (L := L) j).quasiMeasurePreserving).ae
      (memLp_planeWave1 (L := L) (K j)).coeFn_toLp
  filter_upwards [A.coeFn_planeBasis (L := L) K,
    ins_ae j (pw L (K j)) (A.planeBasis d L n (K ∘ j.succAbove)),
    ae_removeNth j (A.coeFn_planeBasis (L := L) (K ∘ j.succAbove)), h1] with X h1 h2 h3 h4
  have h5 : pw L (K j) (X j) = planeWave1 L (K j) (X j) := h4
  rw [h1, h2, h3, h5, A.planeWave_eq_prod, A.planeWave_eq_prod, planeWave1_eq_prod,
    Fin.prod_univ_succAbove _ j]
  rfl

/-- Fourier coefficients of `n_p Ψ`. -/
theorem coeff_occupation (k : Mode d) (Ψ : Fock d L) (K : Fin n → Mode d) :
    coeff ((occupation L k Ψ) n : L2 d L n) K =
      (((Finset.univ.filter fun j => K j = k).card : ℕ) : ℂ) * coeff (Ψ n : L2 d L n) K := by
  cases n with
  | zero =>
    rw [occupation_apply_zero]
    simp [A.coeff_zero]
  | succ n =>
    rw [occupation_apply_succ, coe_creS, coe_annS, map_smul, smul_smul,
      inv_mul_cancel₀ (sqrt_ne n), one_smul, A.coeff_eq_inner, A.coeff_eq_inner, alt_apply,
      inner_sum, Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : (-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (j : ℕ) = 1 := by
      rw [← mul_pow]; simp
    have ho : ⟪pw L (K j), pw L k⟫_ℂ = if K j = k then 1 else 0 :=
      orthonormal_iff_ite.1 (orthonormal_pw (d := d) (L := L)) (K j) k
    rw [inner_smul_right, planeBasis_eq_ins j K, inner_ins, ho,
      inner_ins_left j (pw L (K j)) _ (Ψ (n + 1)).2]
    split_ifs with h
    · rw [h]; ring
    · simp

/-- `n_p ≤ 1`, as a quadratic form. -/
theorem inner_occupation_le (k : Mode d) (Ψ : Fock d L) :
    (⟪Ψ, occupation L k Ψ⟫_ℂ).re ≤ ‖Ψ‖ ^ 2 := by
  have h : ⟪Ψ, occupation L k Ψ⟫_ℂ = ((‖annihilation (pw L k) Ψ‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪Ψ, (annihilation (pw L k)).adjoint (annihilation (pw L k) Ψ)⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h, Complex.ofReal_re]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h1 := (annihilation (pw L k)).le_of_opNorm_le (norm_annihilation_le _) Ψ
  rwa [norm_pw, one_mul] at h1

/-- `n_p ≤ 1` in the Loewner order. -/
theorem occupation_le_one (k : Mode d) : occupation L k ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro Ψ
  have hr := (ContinuousLinearMap.isPositive_iff_complex _).1 (occupation_isPositive (L := L) k) Ψ
  have h1 : ⟪(1 - occupation L k) Ψ, Ψ⟫_ℂ =
      ((‖Ψ‖ ^ 2 - RCLike.re ⟪occupation L k Ψ, Ψ⟫_ℂ : ℝ) : ℂ) := by
    change ⟪Ψ - occupation L k Ψ, Ψ⟫_ℂ = _
    rw [inner_sub_left, inner_self_eq_norm_sq_to_K, ← hr.1]
    simp
  have h2 := inner_occupation_le k Ψ
  rw [← inner_conj_symm, Complex.conj_re] at h2
  rw [h1]
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
  exact ⟨trivial, sub_nonneg.2 h2⟩

/-- `n_p` has norm at most one. -/
theorem norm_occupation_le (k : Mode d) : ‖occupation L k‖ ≤ 1 := by
  have h := norm_annihilation_le (pw L k)
  rw [norm_pw] at h
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  nlinarith [norm_nonneg (annihilation (pw L k))]

end NYMomentum.B

end
