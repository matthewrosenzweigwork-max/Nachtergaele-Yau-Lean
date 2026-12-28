module

public import NYMomentum.Lib.E.Laplace
public import NYMomentum.Lib.K.OneSlot

/-!
# Derivatives of boxed test functions

The momentum of a test function placed on the torus, and integration by parts for one-particle
functions (2264-2292).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ}

/-- The derivative `∂ᵢ f` of a test function in direction `i`. -/
def dCc (f : CcSmooth d) (i : Fin d) : Cc d :=
  ⟨fun x => fderiv ℝ f.1 x (EuclideanSpace.single i 1),
    (f.2.1.continuous_fderiv (by simp)).clm_apply continuous_const, f.2.2.fderiv_apply ℝ _⟩

variable {L : ℝ} [Fact (0 < L)]

/-- Fourier coefficients of boxed functions. -/
theorem inner_pw_tf (k : Mode d) (g : Cc d) (y : Torus d L) :
    ⟪pw L k, tf L g y⟫_ℂ = conj (chr k y) * ⟪pw L k, resLp d L (ccLp g)⟫_ℂ := by
  have h1 : pw L k = chr k y • trn y (pw L k) := by
    rw [trn_pw, smul_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_chr]
    simp
  calc ⟪pw L k, tf L g y⟫_ℂ = ⟪chr k y • trn y (pw L k), tf L g y⟫_ℂ := by rw [← h1]
    _ = _ := by rw [inner_smul_left, tf, LinearIsometry.inner_map_map]

/-- Integration by parts in Fourier space. -/
theorem hat_dCc (f : CcSmooth d) (i : Fin d) (p : Space d) :
    hat (dCc f i).1 p = (Complex.I * (p.ofLp i : ℂ)) * hat f.toCc.1 p := by
  have h := integral_ex_mul_fderiv p (EuclideanSpace.single i (1 : ℝ))
    (f.2.1.of_le (by exact_mod_cast le_top)) f.2.2
  have e : ⟪p, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = p.ofLp i := by
    simp [EuclideanSpace.inner_single_right]
  rw [e] at h
  exact h

/-- The boxed derivative in Fourier space. -/
theorem inner_pw_tf_dCc (f : CcSmooth d) (i : Fin d) (hf : Function.support f.toCc.1 ⊆ cube d L)
    (hf' : Function.support (dCc f i).1 ⊆ cube d L) (y : Torus d L) (k : Mode d) :
    ⟪pw L k, tf L (dCc f i) y⟫_ℂ =
      (Complex.I * ((momentum L k).ofLp i : ℂ)) * ⟪pw L k, tf L f.toCc y⟫_ℂ := by
  rw [inner_pw_tf, inner_pw_tf, inner_pw_ccLp k _ hf, inner_pw_ccLp k _ hf', hat_dCc]
  ring

/-- Coefficients of a one-particle function. -/
theorem coeff_vone (g : H1 d L) (κ : Fin 1 → Mode d) : coeff (vone g) κ = ⟪pw L (κ 0), g⟫_ℂ := by
  have h := inner_pw_oneV (κ 0) (vone g)
  rw [oneV_vone] at h
  rw [h]
  congr 1
  funext s
  rw [Subsingleton.elim s 0]

/-- The momentum of a boxed test function. -/
def tD (L : ℝ) [Fact (0 < L)] (f : CcSmooth d) (y : Torus d L) (_ : Fin 1) (i : Fin d) :
    L2 d L 1 := vone ((-Complex.I) • tf L (dCc f i) y)

/-- **The momentum of a boxed test function is its derivative.** -/
theorem isMomentum_tf (f : CcSmooth d) (hf : Function.support f.toCc.1 ⊆ cube d L)
    (hf' : ∀ i, Function.support (dCc f i).1 ⊆ cube d L) (y : Torus d L) :
    IsMomentum (vone (tf L f.toCc y)) (tD L f y) := by
  intro s i κ
  rw [tD, coeff_vone, coeff_vone, inner_smul_right, inner_pw_tf_dCc f i hf (hf' i),
    Subsingleton.elim s 0]
  linear_combination (-((momentum L (κ 0)).ofLp i : ℂ) * ⟪pw L (κ 0), tf L f.toCc y⟫_ℂ) *
    Complex.I_mul_I

/-- Parseval's identity. -/
theorem inner_eq_tsum_coeff {n : ℕ} (u v : L2 d L n) :
    ⟪u, v⟫_ℂ = ∑' K, conj (coeff u K) * coeff v K := by
  rw [← (A.planeBasis d L n).tsum_inner_mul_inner u v]
  refine tsum_congr fun K => ?_
  rw [← A.coeff_eq_inner, ← inner_conj_symm u, ← A.coeff_eq_inner]

/-- The momentum operators are symmetric. -/
theorem inner_momentum_comm {n : ℕ} {u v : L2 d L n} {Du Dv : Fin n → Fin d → L2 d L n}
    (hu : IsMomentum u Du) (hv : IsMomentum v Dv) (j : Fin n) (i : Fin d) :
    ⟪u, Dv j i⟫_ℂ = ⟪Du j i, v⟫_ℂ := by
  rw [inner_eq_tsum_coeff, inner_eq_tsum_coeff]
  refine tsum_congr fun K => ?_
  rw [hu, hv, map_mul, Complex.conj_ofReal]
  ring

/-- The kinetic form against a function in the domain of the Laplacian. -/
theorem sum_inner_momentum {f f' : H1 d L} (hf : IsKin f f') {Df : Fin 1 → Fin d → L2 d L 1}
    (hD : IsMomentum (vone f) Df) {h : L2 d L 1} {Dh : Fin 1 → Fin d → L2 d L 1}
    (hh : IsMomentum h Dh) :
    ∑ i, ⟪Df 0 i, Dh 0 i⟫_ℂ = 2 * ⟪vone f', h⟫_ℂ := by
  have hs : ∀ i, HasSum (fun K => conj (coeff (Df 0 i) K) * coeff (Dh 0 i) K) ⟪Df 0 i, Dh 0 i⟫_ℂ := by
    intro i
    refine ((A.planeBasis d L 1).hasSum_inner_mul_inner (Df 0 i) (Dh 0 i)).congr_fun fun K => ?_
    rw [← A.coeff_eq_inner, ← inner_conj_symm (Df 0 i), ← A.coeff_eq_inner]
  rw [← (hasSum_sum fun i (_ : i ∈ Finset.univ) => hs i).tsum_eq, inner_eq_tsum_coeff,
    ← tsum_mul_left]
  refine tsum_congr fun K => ?_
  have e1 : ∑ i, conj (coeff (Df 0 i) K) * coeff (Dh 0 i) K =
      ((‖momentum L (K 0)‖ ^ 2 : ℝ) : ℂ) * (conj (coeff (vone f) K) * coeff h K) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hD, hh, map_mul, Complex.conj_ofReal, Real.norm_eq_abs, sq_abs]
    push_cast
    ring
  rw [e1, coeff_vone, coeff_vone, hf (K 0)]
  simp only [map_mul, Complex.conj_ofReal]
  push_cast
  ring

end NYMomentum.K

end
