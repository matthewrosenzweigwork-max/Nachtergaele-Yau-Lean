module

public import NYMomentum.Lib.A.EnergyOperator
public import NYMomentum.Lib.E.Commutator

/-!
# The commutator of two annihilation operators with the Hamiltonian

If `ψ` lies in the domain of `H_n` with `H_n ψ = φ`, then `a(f) ψ` lies in the domain of `H_{n-1}`,
and `a(f) H_n ψ - H_{n-1} a(f) ψ` is given by the field with argument `-½ Δ f` and the commutator
with the pair potential.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {m n : ℕ} {R : ℝ}

/-- The kinetic energy of a momentum configuration. -/
abbrev kinE (L : ℝ) (K : Fin n → Mode d) : ℝ := ∑ j, ‖momentum L (K j)‖ ^ 2 / 2

/-- `f'` is `-½ Δ f`, in Fourier space. -/
def IsKin (f f' : H1 d L) : Prop :=
  ∀ k : Mode d, ⟪pw L k, f'⟫_ℂ = ((‖momentum L k‖ ^ 2 / 2 : ℝ) : ℂ) * ⟪pw L k, f⟫_ℂ

/-- Insertion as a bounded linear map of the inserted function. -/
def insL (φ : L2 d L n) : H1 d L →L[ℂ] L2 d L (n + 1) :=
  LinearMap.mkContinuous
    { toFun := fun f => ins 0 f φ
      map_add' := fun f g => by simp only [ins, map_add, ContinuousLinearMap.comp_add]; rfl
      map_smul' := fun c f => by
        simp only [ins, map_smul, ContinuousLinearMap.comp_smul]; rfl } ‖φ‖ fun f => by
        rw [mul_comm]; exact (norm_ins 0 f φ).le

/-- `insL` applied. -/
theorem insL_apply (φ : L2 d L n) (f : H1 d L) : insL φ f = ins 0 f φ := rfl

/-- Fourier coefficients of a contraction. -/
theorem hasSum_coeff_contr (f : H1 d L) (Θ : L2 d L (n + 1)) (K : Fin n → Mode d) :
    HasSum (fun k : Mode d => conj ⟪pw L k, f⟫_ℂ * coeff Θ (Fin.cons k K : Fin (n + 1) → Mode d))
      (coeff (contr f Θ) K) := by
  have h := (A.torusBasis d L).hasSum_repr f
  simp only [HilbertBasis.repr_apply_apply, ← pw_eq] at h
  have h1 := (h.mapL (insL (A.planeBasis d L n K))).mapL (innerSL ℂ Θ)
  have h2 := h1.star
  have e : star (innerSL ℂ Θ (insL (A.planeBasis d L n K) f)) = coeff (contr f Θ) K := by
    rw [A.coeff_eq_inner, contr, ContinuousLinearMap.adjoint_inner_right]
    exact inner_conj_symm (𝕜 := ℂ) (ins 0 f (A.planeBasis d L n K)) Θ
  rw [e] at h2
  refine h2.congr_fun fun k => ?_
  rw [A.coeff_eq_inner, planeBasis_eq_ins 0, Fin.cons_zero]
  have e2 : (Fin.cons k K : Fin (n + 1) → Mode d) ∘ Fin.succAbove 0 = K := by
    funext i; simp
  rw [e2, map_smul, map_smul, smul_eq_mul, star_mul', ← inner_conj_symm (ins 0 (pw L k) _),
    insL_apply, innerSL_apply_apply]
  rfl

/-- The energy relation of a contraction. -/
theorem energyRel_contr (W : Interaction d R) {f f' : H1 d L} (hf : IsKin f f')
    {ψ φ : L2 d L (n + 1)} (h : A.EnergyRel W (kinE L) 1 ψ φ) :
    A.EnergyRel W (kinE L) 1 (contr f ψ) (contr f φ - contr f' ψ -
      (contr f (A.mulPot W 1 ψ) - A.mulPot W 1 (contr f ψ))) := by
  rw [A.energyRel_iff] at h ⊢
  intro K
  have h1 := hasSum_coeff_contr f φ K
  have h2 := hasSum_coeff_contr f' ψ K
  have h3 := (hasSum_coeff_contr f ψ K).mul_left (kinE L K : ℂ)
  have h4 := hasSum_coeff_contr f (A.mulPot W 1 ψ) K
  have h5 := ((h2.add h3).add h4).congr_fun (g := fun k : Mode d =>
      conj ⟪pw L k, f⟫_ℂ * coeff φ (Fin.cons k K : Fin (n + 1) → Mode d)) fun k => by
    rw [h, hf k, map_mul, Complex.conj_ofReal, kinE, kinE, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    push_cast
    ring
  have h6 := h1.unique h5
  have hsub : ∀ a b : L2 d L n, coeff (a - b) K = coeff a K - coeff b K := by
    intro a b
    rw [A.coeff_eq_inner, A.coeff_eq_inner, A.coeff_eq_inner, inner_sub_right]
  rw [hsub, hsub, hsub, h6]
  ring

/-- The energy relation is symmetric. -/
theorem energyRel_symm (W : Interaction d R) {ψ φ ψ' φ' : L2 d L n}
    (h : A.EnergyRel W (kinE L) 1 ψ φ) (h' : A.EnergyRel W (kinE L) 1 ψ' φ') :
    ⟪φ, ψ'⟫_ℂ = ⟪ψ, φ'⟫_ℂ := by
  rw [A.energyRel_iff] at h h'
  have h1 := (A.planeBasis d L n).hasSum_inner_mul_inner (φ - A.mulPot W 1 ψ) ψ'
  have h2 := (A.planeBasis d L n).hasSum_inner_mul_inner ψ (φ' - A.mulPot W 1 ψ')
  have h3 : ⟪φ - A.mulPot W 1 ψ, ψ'⟫_ℂ = ⟪ψ, φ' - A.mulPot W 1 ψ'⟫_ℂ := by
    refine h1.unique (h2.congr_fun fun K => ?_)
    have e1 : ⟪φ - A.mulPot W 1 ψ, A.planeBasis d L n K⟫_ℂ =
        (kinE L K : ℂ) * ⟪ψ, A.planeBasis d L n K⟫_ℂ := by
      rw [← inner_conj_symm, inner_sub_right, ← A.coeff_eq_inner, ← A.coeff_eq_inner, h,
        add_sub_cancel_right, map_mul, Complex.conj_ofReal, A.coeff_eq_inner, inner_conj_symm]
    have e2 : ⟪A.planeBasis d L n K, φ' - A.mulPot W 1 ψ'⟫_ℂ =
        (kinE L K : ℂ) * ⟪A.planeBasis d L n K, ψ'⟫_ℂ := by
      rw [inner_sub_right, ← A.coeff_eq_inner, ← A.coeff_eq_inner, h', add_sub_cancel_right,
        A.coeff_eq_inner]
    rw [e1, e2]
    ring
  have h4 : ⟪A.mulPot W 1 ψ, ψ'⟫_ℂ = ⟪ψ, A.mulPot W 1 ψ'⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (A.isSelfAdjoint_mulPot W 1)) ψ ψ'
  rw [inner_sub_left, inner_sub_right, h4] at h3
  exact sub_left_injective h3

/-- The energy relation of `a(f) ψ`. -/
theorem energyRel_annS (W : Interaction d R) {f f' : H1 d L} (hf : IsKin f f')
    {ψ φ : sector d L (n + 1)} (h : A.EnergyRel W (kinE L) 1 (ψ : L2 d L (n + 1)) φ) :
    A.EnergyRel W (kinE L) 1 (annS n f ψ : L2 d L n) ((annS n f φ - annS n f' ψ -
      (annS n f (potS W (n + 1) ψ) - potS W n (annS n f ψ)) : sector d L n) : L2 d L n) := by
  have h1 := (energyRel_contr W hf h).smul (Real.sqrt (n + 1) : ℂ)
  convert h1 using 1
  · exact coe_annS f ψ
  · simp only [Submodule.coe_sub, coe_annS, coe_potS, map_smul, smul_sub]

/-- **The commutator of `a(f₂) a(f₁)` with the Hamiltonian** on the domain. -/
theorem energyRel_annS₂ (W : Interaction d R) {f₁ f₁' f₂ f₂' : H1 d L} (h1 : IsKin f₁ f₁')
    (h2 : IsKin f₂ f₂') {ψ φ : sector d L (m + 2)}
    (h : A.EnergyRel W (kinE L) 1 (ψ : L2 d L (m + 2)) φ) :
    A.EnergyRel W (kinE L) 1 (annS m f₂ (annS (m + 1) f₁ ψ) : L2 d L m)
      ((annS m f₂ (annS (m + 1) f₁ φ) - (annS m f₂ (annS (m + 1) f₁' ψ) +
        annS m f₂' (annS (m + 1) f₁ ψ) + commS W f₁ f₂ ψ) : sector d L m) : L2 d L m) := by
  have h3 := energyRel_annS W h2 (energyRel_annS W h1 h)
  convert h3 using 2
  rw [commS]
  simp only [map_sub]
  abel

/-- **The derivative of `⟪ψ, A ψ⟫`**, with `A = (a(g₂) a(g₁))* a(f₂) a(f₁)`. -/
theorem comm_eq (W : Interaction d R) {f₁ f₁' f₂ f₂' g₁ g₁' g₂ g₂' : H1 d L}
    (h1 : IsKin f₁ f₁') (h2 : IsKin f₂ f₂') (h3 : IsKin g₁ g₁') (h4 : IsKin g₂ g₂')
    {ψ φ : sector d L (m + 2)} (h : A.EnergyRel W (kinE L) 1 (ψ : L2 d L (m + 2)) φ) :
    ⟪annS m g₂ (annS (m + 1) g₁ ψ), annS m f₂ (annS (m + 1) f₁ φ)⟫_ℂ -
      ⟪annS m g₂ (annS (m + 1) g₁ φ), annS m f₂ (annS (m + 1) f₁ ψ)⟫_ℂ =
    ⟪annS m g₂ (annS (m + 1) g₁ ψ), annS m f₂ (annS (m + 1) f₁' ψ) +
        annS m f₂' (annS (m + 1) f₁ ψ)⟫_ℂ
      - ⟪annS m g₂ (annS (m + 1) g₁' ψ) + annS m g₂' (annS (m + 1) g₁ ψ),
        annS m f₂ (annS (m + 1) f₁ ψ)⟫_ℂ
      + (⟪annS m g₂ (annS (m + 1) g₁ ψ), commS W f₁ f₂ ψ⟫_ℂ
        - conj ⟪annS m f₂ (annS (m + 1) f₁ ψ), commS W g₁ g₂ ψ⟫_ℂ) := by
  have e := energyRel_symm W (energyRel_annS₂ W h3 h4 h) (energyRel_annS₂ W h1 h2 h)
  rw [← Submodule.coe_inner, ← Submodule.coe_inner, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right (𝕜 := ℂ) _ (_ + _)] at e
  rw [inner_conj_symm]
  linear_combination -e

end NYMomentum.E

end
