module

public import NYMomentum.Lib.B.FourierNorm
public import NYMomentum.Lib.B.Positivity
public import NYMomentum.Lib.L.Homog

/-!
# Slater vectors (tex 1998-2040)

`Ψ_l = a^*(g_{j_1}) ⋯ a^*(g_{j_n}) Ω` for a list `l = [j_1, …, j_n]` without repetitions and an orthonormal
family `g`. The canonical anticommutation relations give the norm, the orthogonality of the vectors with
different index sets and `‖a(f) Ψ_l‖² = ∑_{j ∈ l} |⟨f, g_j⟩|²`, hence the kinetic energy.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.L

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {ι : Type*}

/-- The Slater vector of a list of one-particle functions, in its sector. -/
def slater (g : ι → H1 d L) (v : sector d L 0) : (l : List ι) → sector d L l.length
  | [] => v
  | j :: l => creS l.length (g j) (slater g v l)

/-- The Slater vector in Fock space. -/
def slaterF (g : ι → H1 d L) (v : sector d L 0) (l : List ι) : Fock d L :=
  lp.single 2 l.length (slater g v l)

theorem slaterF_nil (g : ι → H1 d L) (v : sector d L 0) :
    slaterF g v [] = (lp.single 2 0 v : Fock d L) := by
  rw [slaterF, slater]; rfl

theorem slaterF_cons (g : ι → H1 d L) (v : sector d L 0) (j : ι) (l : List ι) :
    slaterF g v (j :: l) = (annihilation (g j)).adjoint (slaterF g v l) := by
  rw [slaterF, slaterF, slater, creation_single]; rfl

theorem ann_cre (f g : H1 d L) (Φ : Fock d L) :
    annihilation g ((annihilation f).adjoint Φ) =
      ⟪g, f⟫_ℂ • Φ - (annihilation f).adjoint (annihilation g Φ) := by
  rw [eq_sub_iff_add_eq]
  exact DFunLike.congr_fun (car f g) Φ

theorem ann_ann (f g : H1 d L) (Φ : Fock d L) :
    annihilation g (annihilation f Φ) = -annihilation f (annihilation g Φ) := by
  rw [eq_neg_iff_add_eq_zero]
  exact DFunLike.congr_fun (car_ann f g) Φ

/-- `‖a^*(f) Φ‖² = ‖f‖² ‖Φ‖² - ‖a(f) Φ‖²`. -/
theorem norm_cre_sq (f : H1 d L) (Φ : Fock d L) :
    ‖(annihilation f).adjoint Φ‖ ^ 2 = ‖f‖ ^ 2 * ‖Φ‖ ^ 2 - ‖annihilation f Φ‖ ^ 2 := by
  have h1 : ⟪(annihilation f).adjoint Φ, (annihilation f).adjoint Φ⟫_ℂ =
      ⟪f, f⟫_ℂ * ⟪Φ, Φ⟫_ℂ - ⟪annihilation f Φ, annihilation f Φ⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left, ann_cre, inner_sub_right, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right]
  simp only [inner_self_eq_norm_sq_to_K] at h1
  exact_mod_cast h1

variable {g : ι → H1 d L} {v : sector d L 0}

theorem ann_slaterF_eq_zero (f : H1 d L) {l : List ι} (h : ∀ j ∈ l, ⟪f, g j⟫_ℂ = 0) :
    annihilation f (slaterF g v l) = 0 := by
  induction l with
  | nil => rw [slaterF_nil, annihilation_single_zero]
  | cons j l ih =>
    rw [slaterF_cons, ann_cre, h j List.mem_cons_self, zero_smul,
      ih fun i hi => h i (List.mem_cons_of_mem _ hi), map_zero, sub_zero]

theorem ann_slaterF_notMem (hg : Orthonormal ℂ g) {j : ι} {l : List ι} (h : j ∉ l) :
    annihilation (g j) (slaterF g v l) = 0 :=
  ann_slaterF_eq_zero _ fun _ hi => hg.2 fun e => h (e ▸ hi)

theorem norm_slaterF (hg : Orthonormal ℂ g) (hv : ‖v‖ = 1) {l : List ι} (hl : l.Nodup) :
    ‖slaterF g v l‖ = 1 := by
  induction l with
  | nil => rw [slaterF_nil, lp.norm_single (by simp), hv]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    have h := norm_cre_sq (g j) (slaterF g v l)
    rw [ann_slaterF_notMem hg hl.1, ih hl.2, hg.1 j, ← slaterF_cons] at h
    have h2 : ‖slaterF g v (j :: l)‖ ^ 2 = 1 := by rw [h]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- `‖a(f) Ψ_l‖² = ∑_{j ∈ l} |⟨f, g_j⟩|²`. -/
theorem norm_ann_slaterF_sq (hg : Orthonormal ℂ g) (hv : ‖v‖ = 1) (f : H1 d L) {l : List ι}
    (hl : l.Nodup) :
    ‖annihilation f (slaterF g v l)‖ ^ 2 = (l.map fun j => ‖⟪f, g j⟫_ℂ‖ ^ 2).sum := by
  induction l with
  | nil => rw [slaterF_nil, annihilation_single_zero]; simp
  | cons j l ih =>
    have hl' := hl
    rw [List.nodup_cons] at hl
    have h0 := ann_slaterF_notMem (v := v) hg hl.1
    have h1 : annihilation (g j) (annihilation f (slaterF g v l)) = 0 := by
      rw [ann_ann, h0, map_zero, neg_zero]
    have h2 := norm_cre_sq (g j) (annihilation f (slaterF g v l))
    rw [h1, hg.1 j, norm_zero] at h2
    have h3 : ⟪⟪f, g j⟫_ℂ • slaterF g v l,
        (annihilation (g j)).adjoint (annihilation f (slaterF g v l))⟫_ℂ = 0 := by
      rw [inner_smul_left, ContinuousLinearMap.adjoint_inner_right, h0, inner_zero_left, mul_zero]
    rw [slaterF_cons, ann_cre, @norm_sub_sq ℂ, h3, h2, norm_smul, norm_slaterF hg hv hl.2, ih hl.2,
      List.map_cons, List.sum_cons]
    simp

/-- Slater vectors with different index sets are orthogonal. -/
theorem inner_slaterF_eq_zero (hg : Orthonormal ℂ g) (hv : ‖v‖ = 1) {l l' : List ι}
    (hl : l.Nodup) {j : ι} (hj : j ∈ l) (hj' : j ∉ l') :
    ⟪slaterF g v l, slaterF g v l'⟫_ℂ = 0 := by
  classical
  have h1 : ‖annihilation (g j) (slaterF g v l)‖ ^ 2 = 1 := by
    rw [norm_ann_slaterF_sq hg hv _ hl, ← List.sum_toFinset _ hl,
      Finset.sum_eq_single j (fun i _ hi => by rw [hg.2 (Ne.symm hi)]; simp)
        (fun h => absurd (List.mem_toFinset.2 hj) h),
      inner_self_eq_norm_sq_to_K, hg.1 j]
    simp
  have h2 : (annihilation (g j)).adjoint (slaterF g v l) = 0 := by
    have h := norm_cre_sq (g j) (slaterF g v l)
    rw [h1, hg.1 j, norm_slaterF hg hv hl] at h
    rw [← norm_eq_zero, ← sq_eq_zero_iff, h]; norm_num
  have h3 := ann_cre (g j) (g j) (slaterF g v l)
  rw [h2, map_zero, inner_self_eq_norm_sq_to_K, hg.1 j] at h3
  have h4 : slaterF g v l = (annihilation (g j)).adjoint (annihilation (g j) (slaterF g v l)) := by
    have := sub_eq_zero.1 h3.symm
    simpa using this
  rw [h4, ContinuousLinearMap.adjoint_inner_left, ann_slaterF_notMem hg hj', inner_zero_right]

/-- The family of all Slater vectors, indexed by finite sets. -/
theorem orthonormal_slaterF (hg : Orthonormal ℂ g) (hv : ‖v‖ = 1) :
    Orthonormal ℂ fun S : Finset ι => slaterF g v S.toList := by
  refine ⟨fun S => norm_slaterF hg hv S.nodup_toList, fun S T hST => ?_⟩
  by_cases h : S ⊆ T
  · obtain ⟨j, hj, hj'⟩ := Finset.not_subset.1 fun h' => hST (h.antisymm h')
    change ⟪slaterF g v S.toList, slaterF g v T.toList⟫_ℂ = 0
    rw [← inner_conj_symm, inner_slaterF_eq_zero hg hv T.nodup_toList (Finset.mem_toList.2 hj)
      (fun h => hj' (Finset.mem_toList.1 h)), map_zero]
  · obtain ⟨j, hj, hj'⟩ := Finset.not_subset.1 h
    exact inner_slaterF_eq_zero hg hv S.nodup_toList (Finset.mem_toList.2 hj)
      (fun h => hj' (Finset.mem_toList.1 h))

/-- The configurations in the support: distinct particles sit in the supports of distinct functions. -/
theorem slater_support (v : sector d L 0) {U : ι → Set (Torus d L)}
    (hU : ∀ j, ∀ᵐ x, g j x ≠ 0 → x ∈ U j) {l : List ι} (hl : l.Nodup) :
    ∀ᵐ X : Config d L l.length, (slater g v l : L2 d L l.length) X ≠ 0 →
      ∃ c : Fin l.length → ι, Function.Injective c ∧ (∀ i, c i ∈ l) ∧ ∀ i, X i ∈ U (c i) := by
  induction l with
  | nil => exact ae_of_all _ fun X _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    have h1 := creation_ae (g j) (slaterF g v l) l.length
    rw [creation_succ, slaterF, lp.single_apply_self] at h1
    have h2 := ae_all_iff.2 fun i : Fin (l.length + 1) => ae_removeNth i (ih hl.2)
    have h3 := ae_all_iff.2 fun i : Fin (l.length + 1) =>
      C.ae_eval (hU j) i
    change ∀ᵐ X : Config d L (l.length + 1),
      (creS l.length (g j) (slater g v l) : L2 d L (l.length + 1)) X ≠ 0 → _
    filter_upwards [h1, h2, h3] with X h1 h2 h3 h
    rw [h1] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    have hi1 := left_ne_zero_of_mul (right_ne_zero_of_mul hi)
    obtain ⟨c, hc1, hc2, hc3⟩ := h2 i (right_ne_zero_of_mul (right_ne_zero_of_mul hi))
    refine ⟨i.insertNth j c, ?_, ?_, ?_⟩
    · have e1 : (i.insertNth j c : Fin (l.length + 1) → ι) i = j := Fin.insertNth_apply_same (α := fun _ => ι) i j c
      have e2 (k) : (i.insertNth j c : Fin (l.length + 1) → ι) (i.succAbove k) = c k :=
        Fin.insertNth_apply_succAbove (α := fun _ => ι) i j c k
      intro a b hab
      induction a using i.succAboveCases with
      | x =>
        induction b using i.succAboveCases with
        | x => rfl
        | p b => rw [e1, e2] at hab; exact absurd (hab ▸ hc2 b) hl.1
      | p a =>
        induction b using i.succAboveCases with
        | x => rw [e1, e2] at hab; exact absurd (hab ▸ hc2 a) hl.1
        | p b => rw [e2, e2] at hab; rw [hc1 hab]
    · refine i.succAboveCases ?_ fun k => ?_
      · rw [Fin.insertNth_apply_same]; exact List.mem_cons_self
      · rw [Fin.insertNth_apply_succAbove]; exact List.mem_cons_of_mem _ (hc2 k)
    · refine i.succAboveCases ?_ fun k => ?_
      · rw [Fin.insertNth_apply_same]; exact h3 i hi1
      · rw [Fin.insertNth_apply_succAbove]; exact hc3 k

/-- The kinetic energy in terms of the occupation numbers. -/
theorem tsum_sqMom (ψ : sector d L n) :
    ∑' K, ENNReal.ofReal (C.sqMom L K * ‖coeff (ψ : L2 d L n) K‖ ^ 2) =
      ∑' k : Mode d, ENNReal.ofReal (‖momentum L k‖ ^ 2) *
        ENNReal.ofReal (‖annihilation (pw L k) (lp.single 2 n ψ : Fock d L)‖ ^ 2) := by
  have h (k : Mode d) : ENNReal.ofReal (‖momentum L k‖ ^ 2) *
      ENNReal.ofReal (‖annihilation (pw L k) (lp.single 2 n ψ : Fock d L)‖ ^ 2) =
      ∑' K : Fin n → Mode d, ENNReal.ofReal (‖momentum L k‖ ^ 2) *
        (((Finset.univ.filter fun j => K j = k).card : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (‖coeff (ψ : L2 d L n) K‖ ^ 2) := by
    have hs := hasSum_inner_occupation k ψ
    rw [← re_inner_occupation, ← hs.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun K => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc]
  rw [tsum_congr h, _root_.tsum_comm]
  refine tsum_congr fun K => ?_
  rw [ENNReal.tsum_mul_right, tsum_card_mul, ENNReal.ofReal_mul (C.sqMom_nonneg K),
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, C.sqMom]
  simp only [EuclideanSpace.real_norm_sq_eq]

/-- A vector with finite kinetic energy has a momentum. -/
theorem exists_isMomentum_of_summable {ψ : L2 d L n}
    (h : Summable fun K => C.sqMom L K * ‖coeff ψ K‖ ^ 2) : ∃ D, IsMomentum ψ D := by
  have h1 (j : Fin n) (i : Fin d) :
      Summable fun K => ‖((momentum L (K j)).ofLp i : ℂ) * coeff ψ K‖ ^ 2 := by
    refine h.of_nonneg_of_le (fun K => by positivity) fun K => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [C.sqMom]
    exact (Finset.single_le_sum (f := fun i => (momentum L (K j)).ofLp i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j => ∑ i, (momentum L (K j)).ofLp i ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  choose D hD using fun (j : Fin n) (i : Fin d) => C.exists_coeff_eq (L := L) (h1 j i)
  exact ⟨D, hD⟩

/-- The kinetic energy of a Slater vector. -/
theorem slater_kinetic (hg : Orthonormal ℂ g) (hv : ‖v‖ = 1) {T : ℝ} (hT : 0 ≤ T)
    (hgT : ∀ j, ∑' k : Mode d, ENNReal.ofReal (‖momentum L k‖ ^ 2) *
      ENNReal.ofReal (‖⟪pw L k, g j⟫_ℂ‖ ^ 2) ≤ ENNReal.ofReal T) {l : List ι} (hl : l.Nodup) :
    ∃ D, IsMomentum (slater g v l : L2 d L l.length) D ∧
      ∑ j, ∑ i, ‖D j i‖ ^ 2 ≤ T * l.length := by
  have h1 : ∑' K, ENNReal.ofReal (C.sqMom L K * ‖coeff (slater g v l : L2 d L l.length) K‖ ^ 2) ≤
      ENNReal.ofReal (T * l.length) := by
    rw [tsum_sqMom]
    have h2 (k : Mode d) : ENNReal.ofReal
        (‖annihilation (pw L k) (lp.single 2 l.length (slater g v l) : Fock d L)‖ ^ 2) =
        (l.map fun j => ENNReal.ofReal (‖⟪pw L k, g j⟫_ℂ‖ ^ 2)).sum := by
      rw [show (lp.single 2 l.length (slater g v l) : Fock d L) = slaterF g v l from rfl,
        norm_ann_slaterF_sq hg hv _ hl]
      clear hl
      induction l with
      | nil => simp
      | cons j l ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ENNReal.ofReal_add
          (by positivity) (List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨j, -, rfl⟩; positivity)),
          ih]
    simp only [h2]
    clear h2 hl
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [_root_.tsum_add, List.length_cons, Nat.cast_succ, mul_add, mul_one, add_comm (T * _),
        ENNReal.ofReal_add hT (by positivity)]
      exact add_le_add (hgT j) ih
  have h0 (K : Fin l.length → Mode d) :
      0 ≤ C.sqMom L K * ‖coeff (slater g v l : L2 d L l.length) K‖ ^ 2 :=
    mul_nonneg (C.sqMom_nonneg K) (by positivity)
  have hs : Summable fun K => C.sqMom L K * ‖coeff (slater g v l : L2 d L l.length) K‖ ^ 2 :=
    (ENNReal.summable_toReal (h1.trans_lt ENNReal.ofReal_lt_top).ne).congr fun K =>
      ENNReal.toReal_ofReal (h0 K)
  obtain ⟨D, hD⟩ := exists_isMomentum_of_summable hs
  refine ⟨D, hD, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs, (hasSum_kin hD).tsum_eq] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

end NYMomentum.L

end
