module

public import NYMomentum.Lib.E.CommLimit
public import NYMomentum.Lib.K.OneSlot

/-!
# Weighted particle numbers

`nw w ψ = (n + 1) ∫ w(x₀) |ψ|²` is the expectation of the particle number with weight `w`. With the
fields of the cut-off point masses it is the limit of `∫ w(z) ‖a(δ_z) ψ‖² dz` (2320-2349).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- A bounded measurable weight on the torus. -/
def BW (b : Torus d L → ℝ) : Prop := Measurable b ∧ ∃ C, ∀ x, |b x| ≤ C

/-- A function of the position of the particle `0`. -/
def at0 (b : Torus d L → ℝ) (X : Config d L (n + 1)) : ℝ := b (X 0)

theorem BW.bddMeas {b : Torus d L → ℝ} (h : BW b) (k : ℕ) (j : Fin k) :
    C.BddMeas (d := d) (L := L) fun X => b (X j) :=
  C.bddMeas_of_bound (h.1.comp (measurable_pi_apply j)) (ae_of_all _ fun X => h.2.choose_spec (X j))

theorem BW.at0 {b : Torus d L → ℝ} (h : BW b) :
    C.BddMeas (at0 b : Config d L (n + 1) → ℝ) := h.bddMeas (n + 1) 0

/-- Multiplication by a weight on the one-particle space. -/
def mulH (b : Torus d L → ℝ) : H1 d L →L[ℂ] H1 d L :=
  oneV ∘L C.mulOp (K.at0 b) ∘L (vone (d := d) (L := L)).toContinuousLinearMap

theorem mulH_apply (b : Torus d L → ℝ) (f : H1 d L) :
    mulH b f = oneV (C.mulOp (K.at0 b) (vone f)) := rfl

/-- Pointwise formula. -/
theorem mulH_ae {b : Torus d L → ℝ} (h : BW b) (f : H1 d L) :
    (mulH b f : Torus d L → ℂ) =ᵐ[volume] fun x => (b x : ℂ) * f x := by
  rw [mulH_apply]
  filter_upwards [oneV_ae (C.mulOp (K.at0 b) (vone f)),
    measurePreserving_diag.quasiMeasurePreserving.ae (C.coeFn_mulOp h.at0 (vone f)),
    measurePreserving_diag.quasiMeasurePreserving.ae (vone_ae f)] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- A weight of the particle `0` acts on the inserted function. -/
theorem mulOp_ins_zero {b : Torus d L → ℝ} (h : BW b) (f : H1 d L) (χ : L2 d L n) :
    C.mulOp (K.at0 b) (ins 0 f χ) = ins 0 (mulH b f) χ := by
  have h1 := mulOp_insF_same (a := b) h.bddMeas 0 χ (vone f)
  rw [insF_apply, insF_apply, oneV_vone] at h1
  exact h1

/-- A weight of the particle `0` acts on the one-particle function. -/
theorem mulOp_hh {b : Torus d L → ℝ} (h : BW b) (χ : L2 d L n) (ψ : L2 d L (n + 1)) :
    C.mulOp (K.at0 b) (hh χ ψ) = hh χ (C.mulOp (K.at0 b) ψ) := by
  refine ext_inner_left ℂ fun u => ?_
  rw [← C.inner_mulOp_symm, hh_apply, hh_apply, inner_smul_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ← C.inner_mulOp_symm]
  congr 2
  exact (mulOp_insF_same (a := b) h.bddMeas 0 χ u).symm

/-- Multiplication by a weight is symmetric. -/
theorem inner_mulH {b : Torus d L → ℝ} (h : BW b) (f g : H1 d L) :
    ⟪f, mulH b g⟫_ℂ = ∫ x, (b x : ℂ) * (conj (f x) * g x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulH_ae h g] with x hx
  rw [hx, RCLike.inner_apply]; ring

theorem inner_mulH_symm {b : Torus d L → ℝ} (h : BW b) (f g : H1 d L) :
    ⟪mulH b f, g⟫_ℂ = ⟪f, mulH b g⟫_ℂ := by
  rw [← inner_conj_symm, inner_mulH h, inner_mulH h, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring

/-- The weighted particle number, computed with the particle `0`. -/
def nw (w : Torus d L → ℝ) (ψ : L2 d L (n + 1)) : ℝ :=
  ((n : ℝ) + 1) * ∫ X, w (X 0) * ‖ψ X‖ ^ 2

/-- `nw` as an inner product. -/
theorem nw_eq_inner {w : Torus d L → ℝ} (h : BW w) (ψ : L2 d L (n + 1)) :
    nw w ψ = ((n : ℝ) + 1) * (⟪ψ, C.mulOp (K.at0 w) ψ⟫_ℂ).re := by
  rw [nw]
  congr 1
  rw [C.inner_mulOp h.at0, ← RCLike.re_eq_complex_re, ← integral_re (C.integrable_mulOp h.at0 ψ ψ)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  exact_mod_cast (Complex.ofReal_re _).symm

/-- Contractions with the cut-off point mass, almost everywhere. -/
theorem annS_dl_ae (S : Finset (Mode d)) (Ψ : sector d L (n + 1)) :
    ∀ᵐ z : Torus d L, (annS n (dl S z) Ψ : L2 d L n) = ∑ k ∈ S,
      (pw L k z * (Real.sqrt (n + 1) : ℂ)) • contr (pw L k) (Ψ : L2 d L (n + 1)) := by
  have h2 : ∀ᵐ z : Torus d L, ∀ k : Mode d, pw L k z = planeWave1 L k z :=
    ae_all_iff.2 fun k => (memLp_planeWave1 k).coeFn_toLp
  filter_upwards [h2] with z hz
  rw [coe_annS_dl]
  exact Finset.sum_congr rfl fun k _ => by rw [hz k]

/-- Weighted integrals of the fields of cut-off point masses, exact formula. -/
theorem integral_dl_pair {b : Torus d L → ℝ} (hb : BW b) (S : Finset (Mode d))
    (Φ Ψ : sector d L (n + 1)) :
    ∫ z, (b z : ℂ) * ⟪annS n (dl S z) Φ, annS n (dl S z) Ψ⟫_ℂ =
      ((n : ℂ) + 1) * ⟪cutP S (Φ : L2 d L (n + 1)),
        C.mulOp (K.at0 b) (cutP S (Ψ : L2 d L (n + 1)))⟫_ℂ := by
  have h1 : ∀ᵐ z : Torus d L, (b z : ℂ) * ⟪annS n (dl S z) Φ, annS n (dl S z) Ψ⟫_ℂ =
      ∑ l ∈ S, ∑ k ∈ S, (((n : ℂ) + 1) * ⟪contr (pw L l) (Φ : L2 d L (n + 1)),
        contr (pw L k) (Ψ : L2 d L (n + 1))⟫_ℂ) * ((b z : ℂ) * (conj (pw L l z) * pw L k z)) := by
    filter_upwards [annS_dl_ae S Φ, annS_dl_ae S Ψ] with z h2 h3
    rw [Submodule.coe_inner, h2, h3, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal, ← sqrt_mul n]
    ring
  have hi : ∀ l k : Mode d, Integrable fun z : Torus d L =>
      (b z : ℂ) * (conj (pw L l z) * pw L k z) := by
    intro l k
    refine (L2.integrable_inner (𝕜 := ℂ) (pw L l) (mulH b (pw L k))).congr ?_
    filter_upwards [mulH_ae hb (pw L k)] with x hx
    rw [hx, RCLike.inner_apply]; ring
  rw [integral_congr_ae h1, integral_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun k _ => (hi l k).const_mul _, cutP_apply, cutP_apply, map_sum,
    sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun k _ => (hi l k).const_mul _, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, mulOp_ins_zero hb, inner_ins, ← inner_mulH hb]
  ring

/-- **The third-particle integral with a weight**, exact formula. -/
theorem integral_third_dl_weight (W : Interaction d R) {b : Torus d L → ℝ} (hb : BW b)
    (S : Finset (Mode d)) (f : H1 d L) (Φ : sector d L (n + 1)) (Ψ : sector d L (n + 2)) :
    ∫ z, (b z : ℂ) * ⟪annS n (dl S z) Φ, annS n (wz W z f) (annS (n + 1) (dl S z) Ψ)⟫_ℂ =
    ((n : ℂ) + 1) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) *
      ⟪C.mulOp (K.at0 b) (cutP S (Φ : L2 d L (n + 1))),
        pairOp W f (cutP S (Ψ : L2 d L (n + 2)))⟫_ℂ := by
  have hbz : ∀ᵐ z : Torus d L, ∀ l : Mode d, mulH b (pw L l) z = (b z : ℂ) * pw L l z :=
    ae_all_iff.2 fun l => mulH_ae hb (pw L l)
  have h1 : ∀ᵐ z : Torus d L, (b z : ℂ) * ⟪annS n (dl S z) Φ,
      annS n (wz W z f) (annS (n + 1) (dl S z) Ψ)⟫_ℂ =
      ∑ l ∈ S, ∑ k ∈ S, (((n : ℂ) + 1) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ)) *
        (conj (mulH b (pw L l) z) * pw L k z * ⟪contr (pw L l) (Φ : L2 d L (n + 1)),
          contr (wz W z f) (contr (pw L k) (Ψ : L2 d L (n + 2)))⟫_ℂ) := by
    filter_upwards [annS_dl_ae S Φ, annS_dl_ae S Ψ, hbz] with z h2 h3 h4
    rw [Submodule.coe_inner, coe_annS _ (annS _ _ _), h2, h3, map_sum, Finset.smul_sum, sum_inner,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_right, h4 l, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal]
    linear_combination ((b z : ℂ) * conj (pw L l z) * pw L k z *
      (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) * ⟪contr (pw L l) (Φ : L2 d L (n + 1)),
          contr (wz W z f) (contr (pw L k) (Ψ : L2 d L (n + 2)))⟫_ℂ) * sqrt_mul n
  have hi := fun (l k : Mode d) => (inner_ins_pairOp W f (mulH b (pw L l)) (pw L k)
    (contr (pw L l) (Φ : L2 d L (n + 1))) (contr (pw L k) (Ψ : L2 d L (n + 2))))
  rw [integral_congr_ae h1, integral_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun k _ => (hi l k).1.const_mul _, cutP_apply, map_sum, sum_inner,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun k _ => (hi l k).1.const_mul _, cutP_apply, map_sum, inner_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, (hi l k).2, mulOp_ins_zero hb]

end NYMomentum.K

end
