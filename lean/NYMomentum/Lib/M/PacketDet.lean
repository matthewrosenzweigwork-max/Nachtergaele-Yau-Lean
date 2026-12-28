module

public import NYMomentum.Lib.M.Packet
public import NYMomentum.Lib.G.TestForm
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Determinants of packets with disjoint supports

`detPk ℓ c` is the unnormalized Slater determinant of the packets of radius `ℓ a / 4` at `c a`. For
disjoint supports the products over different permutations have disjoint supports, too.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The product of packets. -/
@[expose] noncomputable def prodPk (ℓ : Fin n → ℝ) (c : Fin n → Torus d L) (X : Config d L n) : ℝ :=
  ∏ l, pk (ℓ l) (X l - c l)

/-- The derivative of the product in the `i`-th coordinate of particle `j`. -/
@[expose] noncomputable def dprod (ℓ : Fin n → ℝ) (c : Fin n → Torus d L) (j : Fin n) (i : Fin d)
    (X : Config d L n) : ℝ :=
  ∏ l, (if l = j then dpk (ℓ l) i else pk (ℓ l)) (X l - c l)

/-- The signs. -/
@[expose] def sg (σ : Equiv.Perm (Fin n)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)

/-- The determinant of packets. -/
@[expose] noncomputable def detPk (ℓ : Fin n → ℝ) (c : Fin n → Torus d L) (X : Config d L n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), sg σ * prodPk (ℓ ∘ σ) (c ∘ σ) X

/-- Its derivative. -/
@[expose] noncomputable def ddet (ℓ : Fin n → ℝ) (c : Fin n → Torus d L) (j : Fin n) (i : Fin d)
    (X : Config d L n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), sg σ * dprod (ℓ ∘ σ) (c ∘ σ) j i X

/-- Every particle is in the ball of its packet. -/
@[expose] def Near (ℓ : Fin n → ℝ) (c : Fin n → Torus d L) (X : Config d L n) : Prop :=
  ∀ l, ‖rep (X l - c l)‖ ≤ ℓ l / 4

theorem sg_mul_self (σ : Equiv.Perm (Fin n)) : sg σ * sg σ = 1 := by
  rw [sg, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

theorem near_of_prodPk {ℓ : Fin n → ℝ} (hℓ : ∀ l, 0 < ℓ l) {c : Fin n → Torus d L}
    {X : Config d L n} (h : prodPk ℓ c X ≠ 0) : Near ℓ c X := fun l =>
  norm_rep_le_of_pk (hℓ l) (Finset.prod_ne_zero_iff.1 h l (Finset.mem_univ l))

theorem near_of_dprod {ℓ : Fin n → ℝ} (hℓ : ∀ l, 0 < ℓ l) {c : Fin n → Torus d L} {j : Fin n}
    {i : Fin d} {X : Config d L n} (h : dprod ℓ c j i X ≠ 0) : Near ℓ c X := fun l => by
  have h1 := Finset.prod_ne_zero_iff.1 h l (Finset.mem_univ l)
  by_cases hl : l = j
  · rw [ite_eq_left hl] at h1; exact norm_rep_le_of_dpk (hℓ l) h1
  · rw [ite_eq_right hl] at h1; exact norm_rep_le_of_pk (hℓ l) h1

/-- The balls of the packets are pairwise disjoint. -/
@[expose] def Sep (ℓ : Fin n → ℝ) (c : Fin n → Torus d L) : Prop :=
  ∀ a b, a ≠ b → ∀ x : Torus d L, ‖rep (x - c a)‖ ≤ ℓ a / 4 → ¬‖rep (x - c b)‖ ≤ ℓ b / 4

theorem eq_of_near {ℓ : Fin n → ℝ} {c : Fin n → Torus d L} (hs : Sep ℓ c)
    {σ τ : Equiv.Perm (Fin n)} {X : Config d L n} (h1 : Near (ℓ ∘ σ) (c ∘ σ) X)
    (h2 : Near (ℓ ∘ τ) (c ∘ τ) X) : σ = τ := by
  by_contra h
  obtain ⟨l, hl⟩ : ∃ l, σ l ≠ τ l := by
    by_contra! h3; exact h (Equiv.ext h3)
  exact hs _ _ hl (X l) (h1 l) (h2 l)

/-- The square of a signed sum of functions with disjoint supports. -/
theorem sq_sum_of_disjoint {ι : Type*} [Fintype ι] (e F : ι → ℝ) (he : ∀ i, e i * e i = 1)
    (h : ∀ i k, F i ≠ 0 → F k ≠ 0 → i = k) : (∑ i, e i * F i) ^ 2 = ∑ i, F i ^ 2 := by
  classical
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · calc e i * F i * (e i * F i) = (e i * e i) * F i ^ 2 := by ring
      _ = _ := by rw [he, one_mul]
  · intro k _ hk
    by_cases h1 : F i = 0
    · rw [h1]; ring
    by_cases h2 : F k = 0
    · rw [h2]; ring
    · exact absurd (h i k h1 h2).symm hk
  · exact fun h1 => absurd (Finset.mem_univ i) h1

theorem detPk_sq {ℓ : Fin n → ℝ} (hℓ : ∀ l, 0 < ℓ l) {c : Fin n → Torus d L} (hs : Sep ℓ c)
    (X : Config d L n) :
    detPk ℓ c X ^ 2 = ∑ σ : Equiv.Perm (Fin n), prodPk (ℓ ∘ σ) (c ∘ σ) X ^ 2 :=
  sq_sum_of_disjoint _ _ sg_mul_self fun _ _ h1 h2 =>
    eq_of_near hs (near_of_prodPk (fun _ => hℓ _) h1) (near_of_prodPk (fun _ => hℓ _) h2)

theorem ddet_sq {ℓ : Fin n → ℝ} (hℓ : ∀ l, 0 < ℓ l) {c : Fin n → Torus d L} (hs : Sep ℓ c)
    (j : Fin n) (i : Fin d) (X : Config d L n) :
    ddet ℓ c j i X ^ 2 = ∑ σ : Equiv.Perm (Fin n), dprod (ℓ ∘ σ) (c ∘ σ) j i X ^ 2 :=
  sq_sum_of_disjoint _ _ sg_mul_self fun _ _ h1 h2 =>
    eq_of_near hs (near_of_dprod (fun _ => hℓ _) h1) (near_of_dprod (fun _ => hℓ _) h2)

/-- The determinant is antisymmetric. -/
theorem detPk_comp (ℓ : Fin n → ℝ) (c : Fin n → Torus d L) (τ : Equiv.Perm (Fin n))
    (X : Config d L n) : detPk ℓ c (X ∘ τ) = sg τ * detPk ℓ c X := by
  have h (σ : Equiv.Perm (Fin n)) : prodPk (ℓ ∘ σ) (c ∘ σ) (X ∘ τ) =
      prodPk (ℓ ∘ (σ * τ⁻¹ : Equiv.Perm (Fin n))) (c ∘ (σ * τ⁻¹ : Equiv.Perm (Fin n))) X := by
    unfold prodPk
    rw [← Equiv.prod_comp τ fun l =>
      pk ((ℓ ∘ (σ * τ⁻¹ : Equiv.Perm (Fin n))) l) (X l - (c ∘ (σ * τ⁻¹ : Equiv.Perm (Fin n))) l)]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp
  have hsg (σ : Equiv.Perm (Fin n)) : sg σ = sg τ * sg (σ * τ⁻¹) := by
    simp only [sg, ← Int.cast_mul, ← Units.val_mul]
    congr 2
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, mul_left_comm, Int.units_mul_self, mul_one]
  rw [detPk, detPk, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight τ⁻¹) fun σ =>
    sg τ * (sg σ * prodPk (ℓ ∘ σ) (c ∘ σ) X)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h, hsg σ, mul_assoc]
  rfl

/-- Products of packets are smooth. -/
theorem contDiff_prodPk {ℓ : Fin n → ℝ} (hℓ : ∀ l, 0 < ℓ l) (hL : ∀ l, ℓ l < 2 * L)
    (c : Fin n → Torus d L) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun x : Fin n → Fin d → ℝ => prodPk ℓ c (D.cover d L n x) := by
  unfold prodPk
  refine contDiff_prod fun l _ => ?_
  have h1 : (fun x : Fin n → Fin d → ℝ => pk (ℓ l) (D.cover d L n x l - c l)) = fun x =>
      (chiI d (hℓ l)).periodic L fun i =>
        (((x l - (rep (c l)).ofLp) i : ℝ) : AddCircle L) := by
    funext x
    rw [pk_eq_periodic (hℓ l) (hL l)]
    congr 1
    funext i
    have h2 : c l i = (((rep (c l)).ofLp i : ℝ) : AddCircle L) :=
      (congrFun (I.cov_rep (c l)) i).symm
    rw [Pi.sub_apply, Pi.sub_apply, AddCircle.coe_sub, ← h2]
    rfl
  rw [h1]
  have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin n → Fin d → ℝ =>
      x l - (rep (c l)).ofLp := by fun_prop
  exact (contDiff_periodic (L := L) (chiI d (hℓ l)) (contDiff_chiI (hℓ l))).comp h3

theorem detPk_mem_test {ℓ : Fin n → ℝ} (hℓ : ∀ l, 0 < ℓ l) (hL : ∀ l, ℓ l < 2 * L)
    (c : Fin n → Torus d L) : (fun X => ((detPk ℓ c X : ℝ) : ℂ)) ∈ Test d L n := by
  refine G.mem_test_iff.2 (Complex.ofRealCLM.contDiff.comp ?_)
  exact ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_prodPk (fun l => hℓ (σ l)) (fun l => hL (σ l)) (c ∘ σ))

theorem hasDerivAt_prodPk {ℓ : Fin n → ℝ} (hℓ : ∀ l, 0 < ℓ l) (hL : ∀ l, ℓ l < 2 * L)
    (c : Fin n → Torus d L) (j : Fin n) (i : Fin d) (X : Config d L n) :
    HasDerivAt (fun t : ℝ => prodPk ℓ c (X + G.dirT j i t)) (dprod ℓ c j i X) 0 := by
  have h1 (t : ℝ) : prodPk ℓ c (X + G.dirT j i t) =
      pk (ℓ j) (X j - c j + Pi.single i (t : AddCircle L)) *
        ∏ l ∈ Finset.univ.erase j, pk (ℓ l) (X l - c l) := by
    rw [prodPk, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · congr 1
      rw [Pi.add_apply, G.dirT, Pi.single_eq_same, add_sub_right_comm]
    · refine Finset.prod_congr rfl fun l hl => ?_
      rw [Pi.add_apply, G.dirT, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl), add_zero]
  have h2 : dprod ℓ c j i X = dpk (ℓ j) i (X j - c j) *
      ∏ l ∈ Finset.univ.erase j, pk (ℓ l) (X l - c l) := by
    rw [dprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun l hl => by rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
  rw [h2]
  simp_rw [h1]
  exact (hasDerivAt_pk (hℓ j) (hL j) i (X j - c j)).mul_const _

theorem dT_detPk {ℓ : Fin n → ℝ} (hℓ : ∀ l, 0 < ℓ l) (hL : ∀ l, ℓ l < 2 * L)
    (c : Fin n → Torus d L) (j : Fin n) (i : Fin d) (X : Config d L n) :
    G.dT j i (fun X => ((detPk ℓ c X : ℝ) : ℂ)) X = ((ddet ℓ c j i X : ℝ) : ℂ) := by
  have h : HasDerivAt (fun t : ℝ => detPk ℓ c (X + G.dirT j i t)) (ddet ℓ c j i X) 0 :=
    HasDerivAt.fun_sum fun σ _ =>
      (hasDerivAt_prodPk (fun l => hℓ (σ l)) (fun l => hL (σ l)) (c ∘ σ) j i X).const_mul (sg σ)
  exact h.ofReal_comp.deriv

/-- Translation invariance of one-particle integrals. -/
theorem integral_fac (f : Torus d L → ℝ) (c : Torus d L) :
    ∫ x, f (x - c) ^ 2 = ∫ x, f x ^ 2 :=
  integral_sub_right_eq_self (fun x => f x ^ 2) c

theorem integral_prodPk_sq (ℓ : Fin n → ℝ) (c : Fin n → Torus d L) :
    ∫ X, prodPk ℓ c X ^ 2 = ∏ l, ∫ x : Torus d L, pk (ℓ l) x ^ 2 := by
  simp only [prodPk, ← Finset.prod_pow]
  rw [integral_fintype_prod_volume_eq_prod fun l x => pk (ℓ l) (x - c l) ^ 2]
  exact Finset.prod_congr rfl fun l _ => integral_fac _ _

theorem integral_dprod_sq {ℓ : Fin n → ℝ} (hℓ : ∀ l, 0 < ℓ l) (hL : ∀ l, ℓ l < 2 * L)
    (c : Fin n → Torus d L) (j : Fin n) (i : Fin d) :
    ∫ X, dprod ℓ c j i X ^ 2 =
      (ℓ j)⁻¹ ^ 2 * (chiB d i / chiA d) * ∏ l, ∫ x : Torus d L, pk (ℓ l) x ^ 2 := by
  simp only [dprod, ← Finset.prod_pow]
  rw [integral_fintype_prod_volume_eq_prod fun l x =>
    (if l = j then dpk (ℓ l) i else pk (ℓ l)) (x - c l) ^ 2,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun l => ∫ x : Torus d L, pk (ℓ l) x ^ 2) (Finset.mem_univ j),
    integral_fac, ite_eq_left rfl, integral_dpk_sq (hℓ j) (hL j) i, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun l hl => by
    rw [integral_fac, ite_eq_right (Finset.ne_of_mem_erase hl)]

theorem integrable_dprod_sq {ℓ : Fin n → ℝ} (hℓ : ∀ l, 0 < ℓ l) (hL : ∀ l, ℓ l < 2 * L)
    (c : Fin n → Torus d L) (j : Fin n) (i : Fin d) :
    Integrable fun X : Config d L n => dprod ℓ c j i X ^ 2 := by
  simp only [dprod, ← Finset.prod_pow]
  refine Integrable.fintype_prod (f := fun l x =>
    (if l = j then dpk (ℓ l) i else pk (ℓ l)) (x - c l) ^ 2) fun l => ?_
  by_cases hl : l = j
  · simp only [hl, ite_true]
    exact (integrable_dpk_sq (ℓ j) i).comp_sub_right (c j)
  · simp only [hl, ite_false]
    exact (integrable_pk_sq (hℓ l) (hL l)).comp_sub_right (c l)

theorem integrable_prodPk_sq {ℓ : Fin n → ℝ} (hℓ : ∀ l, 0 < ℓ l) (hL : ∀ l, ℓ l < 2 * L)
    (c : Fin n → Torus d L) : Integrable fun X : Config d L n => prodPk ℓ c X ^ 2 := by
  simp only [prodPk, ← Finset.prod_pow]
  exact Integrable.fintype_prod (f := fun l x => pk (ℓ l) (x - c l) ^ 2) fun l =>
    (integrable_pk_sq (hℓ l) (hL l)).comp_sub_right (c l)

end NYMomentum.M

end
