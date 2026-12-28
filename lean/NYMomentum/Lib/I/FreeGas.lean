module

public import NYMomentum.Lib.I.ConstMult
public import NYMomentum.Defs.DensityMatrixGaussian
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Lib.Shared.GaussianLattice

/-!
# The homogeneous free gas

Occupation numbers `N_p = (1 + e^{β(p²/2 - α·p - μ)})^{-1}`, their independence, and the Gaussian
bound uniformly in `L ≥ 1`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

theorem isLocalGibbs_of_homK {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) {Γ : DensityMatrix d L}
    (hΓ : IsGrandCanonical (homK (freeInteraction d) L β μ α) (isSelfAdjoint_homK _ L hβ μ α) Γ) :
    IsLocalGibbs hβ (freeInteraction d) (constM L β μ α) Γ := by
  have h : homK (freeInteraction d) L β μ α = localK (freeInteraction d) (constM L β μ α) :=
    funext fun n => homK_eq_localK hβ μ α n
  have key : ∀ (A : SectorOps d L) (hA : ∀ n, IsSelfAdjoint (A n)),
      A = localK (freeInteraction d) (constM L β μ α) → IsGrandCanonical A hA Γ →
      IsLocalGibbs hβ (freeInteraction d) (constM L β μ α) Γ := by
    rintro A hA rfl h; exact h
  exact key _ _ h hΓ

theorem homK_of_isLocalGibbs {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) {Γ : DensityMatrix d L}
    (hΓ : IsLocalGibbs hβ (freeInteraction d) (constM L β μ α) Γ) :
    IsGrandCanonical (homK (freeInteraction d) L β μ α) (isSelfAdjoint_homK _ L hβ μ α) Γ := by
  have h : homK (freeInteraction d) L β μ α = localK (freeInteraction d) (constM L β μ α) :=
    funext fun n => homK_eq_localK hβ μ α n
  have key : ∀ (A : SectorOps d L) (hA : ∀ n, IsSelfAdjoint (A n)),
      A = localK (freeInteraction d) (constM L β μ α) → IsGrandCanonical A hA Γ := by
    rintro A hA rfl; exact hΓ
  exact key _ _ h

/-- The energy `β(p²/2 - α·p - μ)` of a mode. -/
@[expose] noncomputable def modeE (L β μ : ℝ) (α : Space d) (k : Mode d) : ℝ :=
  β * (‖momentum L k‖ ^ 2 / 2 - ⟪α, momentum L k⟫_ℝ - μ)

/-- Plane waves are eigenfunctions of the one-particle operator with constant multipliers. -/
theorem planeBasis_mem_localGraph {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) (k : Mode d) :
    ((⟨A.planeBasis d L 1 fun _ => k, mem_sector_one _⟩ : sector d L 1),
      ((modeE L β μ α k : ℝ) : ℂ) • (⟨A.planeBasis d L 1 fun _ => k, mem_sector_one _⟩ : sector d L 1)) ∈
      localGraph (freeInteraction d) (constM L β μ α) 1 := by
  rw [← graph_localK hβ, ← homK_eq_localK hβ, mem_graph_homK]
  intro K
  change coeff (((modeE L β μ α k : ℝ) : ℂ) • A.planeBasis d L 1 fun _ => k) K =
    _ * coeff (A.planeBasis d L 1 fun _ => k) K
  rw [A.coeff_smul]
  by_cases h : K = fun _ => k
  · subst h
    congr 2
    simp [homSym, modeE]
  · rw [A.coeff_eq_inner, (A.planeBasis d L 1).orthonormal.2 h, mul_zero, mul_zero]

/-- `Γ a_k* = e^{-E_k} a_k* Γ`. -/
theorem op_creation_pw {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) {Γ : DensityMatrix d L}
    (hΓ : IsLocalGibbs hβ (freeInteraction d) (constM L β μ α) Γ) (k : Mode d) :
    Γ.op ∘L (annihilation (pw L k)).adjoint =
      ((Real.exp (-modeE L β μ α k) : ℝ) : ℂ) • ((annihilation (pw L k)).adjoint ∘L Γ.op) := by
  have h := op_creation hβ _ hΓ (planeBasis_mem_localGraph hβ μ α k)
  rwa [oneV_planeBasis] at h

/-- `n_l` commutes with `a_k` for `l ≠ k`. -/
theorem occupation_comm_annihilation {k l : Mode d} (h : l ≠ k) :
    occupation L l ∘L annihilation (pw L k) = annihilation (pw L k) ∘L occupation L l := by
  have h1 := car (pw L l) (pw L k)
  have h2 := car_ann (pw L l) (pw L k)
  rw [orthonormal_pw.2 h.symm, zero_smul] at h1
  have h1' := eq_neg_of_add_eq_zero_left h1
  have h2' := eq_neg_of_add_eq_zero_left h2
  change ((annihilation (pw L l)).adjoint ∘L annihilation (pw L l)) ∘L annihilation (pw L k) =
    annihilation (pw L k) ∘L ((annihilation (pw L l)).adjoint ∘L annihilation (pw L l))
  rw [← ContinuousLinearMap.comp_assoc (annihilation (pw L k)), h1', ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, h2',
    ContinuousLinearMap.comp_neg, neg_neg]

theorem occupation_adjoint (l : Mode d) : (occupation L l).adjoint = occupation L l :=
  (occupation_isPositive l).isSelfAdjoint.adjoint_eq

theorem occupation_comm_creation {k l : Mode d} (h : l ≠ k) :
    occupation L l ∘L (annihilation (pw L k)).adjoint =
      (annihilation (pw L k)).adjoint ∘L occupation L l := by
  have h1 := congrArg ContinuousLinearMap.adjoint (occupation_comm_annihilation (L := L) h)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, occupation_adjoint] at h1
  exact h1.symm

/-- Products of other occupation numbers commute with `a_k*`. -/
theorem prod_comm_creation {k : Mode d} {l : List (Mode d)} (h : k ∉ l) :
    (l.map (occupation L)).prod ∘L (annihilation (pw L k)).adjoint =
      (annihilation (pw L k)).adjoint ∘L (l.map (occupation L)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mem_cons, not_or] at h
    rw [List.map_cons, List.prod_cons]
    change (occupation L a ∘L (l.map (occupation L)).prod) ∘L _ = _ ∘L (occupation L a ∘L _)
    rw [ContinuousLinearMap.comp_assoc, ih h.2, ← ContinuousLinearMap.comp_assoc,
      occupation_comm_creation (Ne.symm h.1), ContinuousLinearMap.comp_assoc]

/-- `Tr(Γ n_k X) = (1 + e^{E_k})^{-1} Tr(Γ X)` if `X` commutes with `a_k*`. -/
theorem ev_occupation_comp {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) {Γ : DensityMatrix d L}
    (hΓ : IsLocalGibbs hβ (freeInteraction d) (constM L β μ α) Γ) (k : Mode d)
    {X : Fock d L →L[ℂ] Fock d L}
    (hX : X ∘L (annihilation (pw L k)).adjoint = (annihilation (pw L k)).adjoint ∘L X) :
    ev Γ (occupation L k ∘L X) = ((1 / (1 + Real.exp (modeE L β μ α k)) : ℝ) : ℂ) * ev Γ X := by
  set a := annihilation (pw L k) with ha
  set E := modeE L β μ α k
  have h1 := ev_comp_of_commute_scalar Γ (op_creation_pw hβ μ α hΓ k) (a ∘L X)
  have h2 : (a ∘L X) ∘L a.adjoint = X - occupation L k ∘L X := by
    have h3 := car (pw L k) (pw L k)
    rw [inner_self_eq_norm_sq_to_K, norm_pw] at h3
    have h4 : a ∘L a.adjoint = ContinuousLinearMap.id ℂ _ - occupation L k := by
      rw [eq_sub_iff_add_eq]
      refine h3.trans ?_
      simp
    rw [ContinuousLinearMap.comp_assoc, hX, ← ContinuousLinearMap.comp_assoc, h4,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]
  rw [h2, ev_sub] at h1
  have h5 : ev Γ (occupation L k ∘L X) =
      ((Real.exp (-E) : ℝ) : ℂ) * (ev Γ X - ev Γ (occupation L k ∘L X)) := h1
  have he : ((Real.exp (-E) : ℝ) : ℂ) * ((Real.exp E : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have h0 : (1 + ((Real.exp E : ℝ) : ℂ)) ≠ 0 := by
    have : (1 + Real.exp E : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, one_div, inv_mul_eq_div,
    eq_div_iff h0]
  linear_combination ((Real.exp E : ℝ) : ℂ) * h5 + (ev Γ X - ev Γ (occupation L k ∘L X)) * he

/-- The occupation numbers of the homogeneous free gas. -/
theorem N_free {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) {Γ : DensityMatrix d L}
    (hΓ : IsLocalGibbs hβ (freeInteraction d) (constM L β μ α) Γ) (k : Mode d) :
    Γ.N k = 1 / (1 + Real.exp (modeE L β μ α k)) := by
  have h := ev_occupation_comp hβ μ α hΓ k (X := ContinuousLinearMap.id ℂ _)
    (by rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id])
  rw [ContinuousLinearMap.comp_id, ev_one, mul_one] at h
  change (ev Γ (occupation L k)).re = _
  rw [h, Complex.ofReal_re]

/-- Independence of the occupation numbers, for lists without repetition. -/
theorem ev_prod_occupation {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) {Γ : DensityMatrix d L}
    (hΓ : IsLocalGibbs hβ (freeInteraction d) (constM L β μ α) Γ) {l : List (Mode d)}
    (hl : l.Nodup) : ev Γ (l.map (occupation L)).prod = (((l.map Γ.N).prod : ℝ) : ℂ) := by
  induction l with
  | nil => exact (ev_one Γ).trans (by simp)
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Complex.ofReal_mul,
      ← ih hl.2, N_free hβ μ α hΓ a]
    exact ev_occupation_comp hβ μ α hΓ a (prod_comm_creation hl.1)

/-- Completing the square. -/
theorem fermi_gaussian_bound {β : ℝ} (μ : ℝ) (α : Space d) {c : ℝ} (hc : c < β / 2) (hβ : 0 < β)
    (p : Space d) :
    Real.exp (c * ‖p‖ ^ 2) * (1 / (1 + Real.exp (β * (‖p‖ ^ 2 / 2 - ⟪α, p⟫_ℝ - μ)))) ≤
      Real.exp ((β * ‖α‖) ^ 2 / (2 * (β / 2 - c)) + β * μ) *
        Real.exp (-(β / 2 - c) * ‖p‖ ^ 2 / 2) := by
  have hδ : 0 < β / 2 - c := by linarith
  set δ := β / 2 - c with hδ'
  set E := β * (‖p‖ ^ 2 / 2 - ⟪α, p⟫_ℝ - μ) with hE
  have h1 : 1 / (1 + Real.exp E) ≤ Real.exp (-E) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : β * ⟪α, p⟫_ℝ ≤ β * ‖α‖ * ‖p‖ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (real_inner_le_norm α p) hβ.le
  have h3 : (β * ‖α‖) ^ 2 / (2 * δ) + δ * ‖p‖ ^ 2 / 2 - β * ‖α‖ * ‖p‖ =
      (β * ‖α‖ - δ * ‖p‖) ^ 2 / (2 * δ) := by field_simp; ring
  have h4 : 0 ≤ (β * ‖α‖ - δ * ‖p‖) ^ 2 / (2 * δ) := by positivity
  have h5 : c * ‖p‖ ^ 2 = β / 2 * ‖p‖ ^ 2 - δ * ‖p‖ ^ 2 := by rw [hδ']; ring
  rw [h5, hE]
  linarith

/-- The Gaussian bound, uniformly in `L ≥ 1`. -/
theorem gaussian_free_le {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) {c : ℝ} (hc : c < β / 2)
    {Γ : DensityMatrix d L} (hL : 1 ≤ L)
    (hΓ : IsLocalGibbs hβ (freeInteraction d) (constM L β μ α) Γ) :
    Γ.gaussian c ≤ ENNReal.ofReal (Real.exp ((β * ‖α‖) ^ 2 / (2 * (β / 2 - c)) + β * μ) *
      (1 + 1 / (2 * √(Real.pi * ((β / 2 - c) / 2)))) ^ d) := by
  have hδ : 0 < (β / 2 - c) / 2 := by linarith
  set C := Real.exp ((β * ‖α‖) ^ 2 / (2 * (β / 2 - c)) + β * μ)
  obtain ⟨h1, h2⟩ := Shared.gaussian_lattice_sum_le (d := d) hδ hL
  have hL' : 0 < L ^ d := pow_pos Fact.out d
  have h3 (k : Mode d) : ENNReal.ofReal (Real.exp (c * ‖momentum L k‖ ^ 2) * Γ.N k) ≤
      ENNReal.ofReal (C * Real.exp (-((β / 2 - c) / 2) * ‖momentum L k‖ ^ 2)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [N_free hβ μ α hΓ k]
    refine (fermi_gaussian_bound μ α hc hβ (momentum L k)).trans (le_of_eq ?_)
    congr 2; ring
  rw [DensityMatrix.gaussian]
  refine (mul_le_mul_right (_root_.tsum_le_tsum h3) _).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (h1.mul_left C), tsum_mul_left,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

end NYMomentum.I

end
