module

public import NYMomentum.Lib.I.Kms
public import NYMomentum.Lib.A.SectorPerm
public import NYMomentum.Defs.HomK
public import NYMomentum.Support.GraphHomK
public import NYMomentum.Support.IsSelfAdjointHomK
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal

/-!
# Constant multipliers

For `W = 0` the operator `β (T - α·P - μ 𝒩)` defined in Fourier space equals the form operator with
the constant multipliers `β`, `β α`, `β μ`: the form operator is contained in it, and both are
self-adjoint.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The constant multipliers of `β (T - α·P - μ 𝒩)`. -/
@[expose] noncomputable def constM (L : ℝ) [Fact (0 < L)] (β μ : ℝ) (α : Space d) :
    Multipliers d L β where
  ζ _ := β * μ
  ξ _ := β • α
  β _ := β
  meas := ⟨measurable_const, measurable_const, measurable_const⟩
  bdd := ⟨max |β * μ| (max ‖β • α‖ |β|), .of_forall fun _ =>
    ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩⟩
  lower := .of_forall fun _ => le_rfl

theorem mulOp_const (c : ℝ) (f : L2 d L n) : C.mulOp (fun _ => c) f = (c : ℂ) • f := by
  refine Lp.ext ?_
  have hc : C.BddMeas (d := d) (L := L) (n := n) fun _ => c :=
    C.bddMeas_of_bound measurable_const (.of_forall fun _ => le_rfl)
  filter_upwards [C.coeFn_mulOp hc f, Lp.coeFn_smul (c : ℂ) f] with X h1 h2
  rw [h1, h2]; rfl

/-- The symbol of `β (T - α·P - μ 𝒩)`. -/
@[expose] noncomputable def homSym (L β μ : ℝ) (α : Space d) (K : Fin n → Mode d) : ℝ :=
  β * (∑ j, (‖momentum L (K j)‖ ^ 2 / 2 - ⟪α, momentum L (K j)⟫_ℝ) - μ * n)

omit [Fact (0 < L)] in
theorem homSym_comp (β μ : ℝ) (α : Space d) (σ : Equiv.Perm (Fin n)) (K : Fin n → Mode d) :
    homSym L β μ α (K ∘ σ) = homSym L β μ α K := by
  unfold homSym
  rw [← Equiv.sum_comp σ fun j => ‖momentum L (K j)‖ ^ 2 / 2 - ⟪α, momentum L (K j)⟫_ℝ]
  rfl

theorem mem_graph_homK (β μ : ℝ) (α : Space d) (u v : sector d L n) :
    (u, v) ∈ (homK (freeInteraction d) L β μ α n).graph ↔
      ∀ K, coeff (v : L2 d L n) K = (homSym L β μ α K : ℂ) * coeff (u : L2 d L n) K := by
  rw [graph_homK]
  refine forall_congr' fun K => ?_
  have h1 (X : Config d L n) : pairPotential (freeInteraction d) X = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => periodic_free _
  simp only [h1, mul_zero, Complex.ofReal_zero, zero_mul, integral_zero, add_zero]
  rfl

theorem isMomentum_planeBasis (K : Fin n → Mode d) :
    IsMomentum (A.planeBasis d L n K)
      fun j i => ((momentum L (K j)).ofLp i : ℂ) • A.planeBasis d L n K := by
  intro j i K'
  rw [A.coeff_smul, A.coeff_eq_inner]
  by_cases h : K' = K
  · rw [h]
  · rw [(A.planeBasis d L n).orthonormal.2 h, mul_zero, mul_zero]

theorem isMomentum_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) {g : ι → L2 d L n}
    {Dg : ι → Fin n → Fin d → L2 d L n} (h : ∀ i, IsMomentum (g i) (Dg i)) :
    IsMomentum (∑ i ∈ s, c i • g i) (∑ i ∈ s, c i • Dg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using C.isMomentum_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact C.isMomentum_add (C.isMomentum_smul _ (h a)) ih

theorem localForm_sum_right {R βs : ℝ} (W : Interaction d R) (m : Multipliers d L βs) {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (g : ι → L2 d L n) (Dg : ι → Fin n → Fin d → L2 d L n)
    (f : L2 d L n) (Df : Fin n → Fin d → L2 d L n) :
    localForm W m f (∑ i ∈ s, c i • g i) Df (∑ i ∈ s, c i • Dg i) =
      ∑ i ∈ s, c i * localForm W m f (g i) Df (Dg i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := C.localForm_smul_right W m 0 f 0 Df 0
    rw [zero_smul, zero_smul, zero_mul] at h
    simpa using h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      C.localForm_add_right, C.localForm_smul_right, ih]

/-- The form with constant multipliers against a plane wave. -/
theorem localForm_const_planeBasis (β μ : ℝ) (α : Space d) {u : L2 d L n}
    {D : Fin n → Fin d → L2 d L n} (hD : IsMomentum u D) (K : Fin n → Mode d) :
    localForm (freeInteraction d) (constM L β μ α) u (A.planeBasis d L n K) D
      (fun j i => ((momentum L (K j)).ofLp i : ℂ) • A.planeBasis d L n K) =
      (homSym L β μ α K : ℂ) * ⟪u, A.planeBasis d L n K⟫_ℂ := by
  have hD' (j : Fin n) (i : Fin d) : ⟪D j i, A.planeBasis d L n K⟫_ℂ =
      ((momentum L (K j)).ofLp i : ℂ) * ⟪u, A.planeBasis d L n K⟫_ℂ := by
    rw [← inner_conj_symm, ← A.coeff_eq_inner, hD, map_mul, Complex.conj_ofReal,
      A.coeff_eq_inner, inner_conj_symm]
  have eB (j : Fin n) (f : L2 d L n) : C.mulOp (C.symB (constM L β μ α) j) f = (β : ℂ) • f :=
    mulOp_const β f
  have eZ (j : Fin n) (f : L2 d L n) :
      C.mulOp (C.symZ (constM L β μ α) j) f = ((β * μ : ℝ) : ℂ) • f := mulOp_const (β * μ) f
  have eX (j : Fin n) (i : Fin d) (f : L2 d L n) :
      C.mulOp (C.symX (constM L β μ α) j i) f = ((β * α.ofLp i : ℝ) : ℂ) • f :=
    mulOp_const (β * α.ofLp i) f
  rw [C.localForm_eq, inner_symV_free]
  simp only [eB, eZ, eX, inner_smul_right, hD']
  have h1 (j : Fin n) : ‖momentum L (K j)‖ ^ 2 / 2 - ⟪α, momentum L (K j)⟫_ℝ =
      ∑ i, ((momentum L (K j)).ofLp i ^ 2 / 2 - α.ofLp i * (momentum L (K j)).ofLp i) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_sub_distrib, Finset.sum_div, PiLp.inner_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  simp only [homSym, h1]
  push_cast
  simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  · ring

/-- `β (T - α·P - μ 𝒩)` is the form operator with constant multipliers. -/
theorem homK_eq_localK {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) (n : ℕ) :
    homK (freeInteraction d) L β μ α n = localK (freeInteraction d) (constM L β μ α) n := by
  refine (LinearPMap.eq_of_le_of_isSelfAdjoint (isSelfAdjoint_localK hβ _ _ n)
    (isSelfAdjoint_homK _ L hβ μ α n) (LinearPMap.le_of_le_graph fun x hx => ?_)).symm
  obtain ⟨u, v⟩ := x
  rw [graph_localK hβ] at hx
  obtain ⟨D, hD, h⟩ := hx
  rw [mem_graph_homK]
  intro K
  set φ := A.antisymm d L n (A.planeBasis d L n K) with hφ
  have hφm : φ ∈ sector d L n := A.antisymm_mem _
  have hin (w : sector d L n) : ⟪φ, (w : L2 d L n)⟫_ℂ = coeff (w : L2 d L n) K := by
    rw [← inner_conj_symm, hφ, A.inner_antisymm w.2, inner_conj_symm, A.coeff_eq_inner]
  have hsum : φ = ∑ σ : Equiv.Perm (Fin n),
      ((n.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ)) • A.planeBasis d L n (K ∘ σ.symm) := by
    rw [hφ, A.antisymm_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [A.permOp_planeBasis, smul_smul]
  have hDφ := isMomentum_sum (L := L) Finset.univ
    (fun σ : Equiv.Perm (Fin n) => (n.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ))
    (fun σ => isMomentum_planeBasis (L := L) (K ∘ σ.symm))
  rw [← hsum] at hDφ
  have h1 := h ⟨φ, hφm⟩ _ hDφ
  have h2 := localForm_sum_right (freeInteraction d) (constM L β μ α) Finset.univ
    (fun σ : Equiv.Perm (Fin n) => (n.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ))
    (fun σ => A.planeBasis d L n (K ∘ σ.symm))
    (fun σ j i => ((momentum L ((K ∘ σ.symm) j)).ofLp i : ℂ) • A.planeBasis d L n (K ∘ σ.symm))
    (u : L2 d L n) D
  rw [← hsum] at h2
  simp only [localForm_const_planeBasis β μ α hD, homSym_comp] at h2
  have h3 : localForm (freeInteraction d) (constM L β μ α) (u : L2 d L n) φ D
      (∑ σ : Equiv.Perm (Fin n), ((n.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ)) •
        fun j i => ((momentum L ((K ∘ σ.symm) j)).ofLp i : ℂ) • A.planeBasis d L n (K ∘ σ.symm)) =
      (homSym L β μ α K : ℂ) * ⟪(u : L2 d L n), φ⟫_ℂ := by
    refine h2.trans ?_
    conv_rhs => rw [hsum, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [inner_smul_right]; ring
  have h4 := congrArg conj h3
  rw [C.localForm_conj, map_mul, Complex.conj_ofReal, inner_conj_symm, hin u] at h4
  rw [← h4, ← hin v]
  exact h1.symm

end NYMomentum.I

end
