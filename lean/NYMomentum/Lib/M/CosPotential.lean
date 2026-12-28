module

public import NYMomentum.Defs.IsCosEigen
public import NYMomentum.Defs.RelOdd
public import NYMomentum.Lib.C.MulOp
public import NYMomentum.Lib.C.SectorCoeff

/-!
# The cosine potential in Fourier space

Multiplication by `v cos(2π(x₁-x₂)/L)` shifts the relative momentum by `±1`. Odd functions of the
relative coordinate are given by an odd sequence of coefficients.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {L : ℝ} [Fact (0 < L)]

/-- The modes `(j,-j)`. -/
@[expose] def diag (j : ℤ) : Fin 2 → Mode 1 := fun i _ => if i = 0 then j else -j

theorem diag_add (j k : ℤ) : diag j + diag k = diag (j + k) := by
  funext i a
  fin_cases i <;> simp [diag, add_comm]

theorem diag_sub (j k : ℤ) : diag j - diag k = diag (j - k) := by
  funext i a
  fin_cases i <;> simp [diag]; ring

theorem diag_injective : Function.Injective diag := fun j k h => by
  simpa [diag] using congrFun (congrFun h 0) 0

theorem diag_zero_add (j : ℤ) : diag j 0 + diag j 1 = 0 := by
  funext a
  simp [diag]

theorem eq_diag {K : Fin 2 → Mode 1} (h : K 0 + K 1 = 0) : K = diag (K 0 0) := by
  funext i a
  obtain rfl : a = 0 := Subsingleton.elim _ _
  have h1 : K 0 0 + K 1 0 = 0 := congrFun h 0
  fin_cases i
  · simp [diag]
  · simp [diag]; linarith

theorem diag_swap (j : ℤ) : diag j ∘ Equiv.swap 0 1 = diag (-j) := by
  funext i a
  fin_cases i <;> simp [diag]

omit [Fact (0 < L)] in
theorem planeWave_add_diag (K : Fin 2 → Mode 1) (X : Config 1 L 2) :
    planeWave L (K + diag 1) X = planeWave L K X * AddCircle.fourier 1 (X 0 0 - X 1 0) := by
  have h : (AddCircle.fourier 1 (X 0 0 - X 1 0) : ℂ) =
      AddCircle.fourier 1 (X 0 0) * AddCircle.fourier (-1) (X 1 0) := by
    rw [AddCircle.fourier_apply, AddCircle.fourier_apply, AddCircle.fourier_apply, one_zsmul,
      one_zsmul, neg_one_zsmul, sub_eq_add_neg, AddCircle.toCircle_add, Circle.coe_mul]
  rw [h]
  simp only [planeWave, Fin.prod_univ_two, Finset.univ_unique, Finset.prod_singleton, Pi.add_apply,
    diag, Fin.default_eq_zero, ite_true, one_ne_zero, ite_false, AddCircle.fourier_add]
  ring

omit [Fact (0 < L)] in
theorem planeWave_sub_diag (K : Fin 2 → Mode 1) (X : Config 1 L 2) :
    planeWave L (K - diag 1) X = planeWave L K X * conj (AddCircle.fourier 1 (X 0 0 - X 1 0)) := by
  have h := planeWave_add_diag (K - diag 1) X
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, Complex.mul_conj, AddCircle.fourier_apply, Complex.normSq_eq_norm_sq,
    Circle.norm_coe]
  simp

/-- The cosine potential. -/
@[expose] noncomputable def cosW (v L : ℝ) (X : Config 1 L 2) : ℝ :=
  v * (AddCircle.fourier 1 (X 0 0 - X 1 0) : ℂ).re

omit [Fact (0 < L)] in
theorem abs_cosW_le (v : ℝ) (X : Config 1 L 2) : |cosW v L X| ≤ |v| := by
  rw [cosW, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg v) ((Complex.abs_re_le_norm _).trans ?_)
  rw [AddCircle.fourier_apply, Circle.norm_coe]

theorem bddMeas_cosW (v : ℝ) : C.BddMeas (cosW v L) := by
  refine C.bddMeas_of_bound ?_ (.of_forall (abs_cosW_le v))
  have h : Continuous (cosW v L) := by unfold cosW; fun_prop
  exact h.measurable

/-- The potential term of the eigenvalue equation is a coefficient of `V ψ`. -/
theorem integral_cos (v : ℝ) (ψ : L2 1 L 2) (K : Fin 2 → Mode 1) :
    ∫ X, conj (planeWave L K X) *
      (((v : ℂ) * (AddCircle.fourier 1 (X 0 0 - X 1 0) : ℂ).re) * ψ X) =
      coeff (C.mulOp (cosW v L) ψ) K := by
  refine integral_congr_ae ?_
  filter_upwards [C.coeFn_mulOp (bddMeas_cosW v) ψ] with X h
  rw [h, cosW, Complex.ofReal_mul]

/-- The potential shifts the relative momentum. -/
theorem coeff_cos (v : ℝ) (ψ : L2 1 L 2) (K : Fin 2 → Mode 1) :
    coeff (C.mulOp (cosW v L) ψ) K =
      (v / 2 : ℝ) * (coeff ψ (K + diag 1) + coeff ψ (K - diag 1)) := by
  have h : C.mulOp (cosW v L) (C.planeBasis 1 L 2 K) = ((v / 2 : ℝ) : ℂ) •
      (C.planeBasis 1 L 2 (K + diag 1) + C.planeBasis 1 L 2 (K - diag 1)) := by
    refine Lp.ext ?_
    filter_upwards [C.coeFn_mulOp (bddMeas_cosW v) (C.planeBasis 1 L 2 K), C.coeFn_planeBasis K,
      C.coeFn_planeBasis (d := 1) (L := L) (K + diag 1),
      C.coeFn_planeBasis (d := 1) (L := L) (K - diag 1),
      Lp.coeFn_smul (((v / 2 : ℝ) : ℂ))
        (C.planeBasis 1 L 2 (K + diag 1) + C.planeBasis 1 L 2 (K - diag 1)),
      Lp.coeFn_add (C.planeBasis 1 L 2 (K + diag 1)) (C.planeBasis 1 L 2 (K - diag 1))]
      with X h1 h2 h3 h4 h5 h6
    rw [h1, h5, Pi.smul_apply, h6, Pi.add_apply, h2, h3, h4, planeWave_add_diag, planeWave_sub_diag,
      ← mul_add, Complex.add_conj, cosW, smul_eq_mul]
    push_cast
    ring
  rw [← C.inner_planeBasis, ← C.inner_mulOp_symm, h, inner_smul_left, Complex.conj_ofReal,
    inner_add_left, C.inner_planeBasis, C.inner_planeBasis]

/-- The eigenvalue equation in terms of coefficients. -/
theorem isCosEigen_iff (v E : ℝ) (ψ : L2 1 L 2) : IsCosEigen v E ψ ↔ ∀ K : Fin 2 → Mode 1,
    ((∑ j, ‖momentum L (K j)‖ ^ 2 / 2 : ℝ) : ℂ) * coeff ψ K + coeff (C.mulOp (cosW v L) ψ) K =
      E * coeff ψ K :=
  forall_congr' fun K => by rw [integral_cos]

/-- The two-particle sector in terms of coefficients. -/
theorem mem_sector_two (ψ : L2 1 L 2) :
    ψ ∈ sector 1 L 2 ↔ ∀ K : Fin 2 → Mode 1, coeff ψ (K ∘ Equiv.swap 0 1) = -coeff ψ K := by
  rw [C.mem_sector_iff_coeff]
  constructor
  · intro h K
    rw [h, Equiv.Perm.sign_swap (by decide)]
    simp
  · intro h σ K
    have h2 : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
    rcases h2 σ with rfl | rfl
    · simp
    · rw [h, Equiv.Perm.sign_swap (by decide)]
      simp

theorem norm_momentum_diag (j : ℤ) (i : Fin 2) :
    ‖momentum L (diag j i)‖ = 2 * Real.pi / L * |(j : ℝ)| := by
  have hL : (0 : ℝ) < L := Fact.out
  rw [EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  change |2 * Real.pi / L * ((diag j i default : ℤ) : ℝ)| = _
  rw [abs_mul, abs_of_pos (by positivity)]
  congr 1
  fin_cases i <;> simp [diag]

end NYMomentum.M

end
