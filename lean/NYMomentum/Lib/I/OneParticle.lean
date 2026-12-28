module

public import NYMomentum.Lib.I.StateTrace

/-!
# Existence and uniqueness of the one-particle density matrix

The creation operator is linear in its argument, so `(g, f) ↦ Tr(Γ a(f)* a(g))` is a bounded
sesquilinear form; Riesz representation gives `γ`, and the CAR give `0 ≤ γ ≤ 1`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

theorem ins_add_left (j : Fin (n + 1)) (f g : H1 d L) (φ : L2 d L n) :
    ins j (f + g) φ = ins j f φ + ins j g φ := by
  rw [ins_apply, ins_apply, ins_apply, Lp.prodMul_add_left, map_add]

theorem ins_smul_left (j : Fin (n + 1)) (c : ℂ) (f : H1 d L) (φ : L2 d L n) :
    ins j (c • f) φ = c • ins j f φ := by
  rw [ins_apply, ins_apply, Lp.prodMul_smul_left, map_smul]

theorem creS_add_left (f g : H1 d L) (φ : sector d L n) :
    creS n (f + g) φ = creS n f φ + creS n g φ := by
  refine Subtype.ext ?_
  rw [Submodule.coe_add, coe_creS, coe_creS, coe_creS, alt_apply, alt_apply, alt_apply,
    ← smul_add, ← Finset.sum_add_distrib]
  simp only [ins_add_left, smul_add]

theorem creS_smul_left (c : ℂ) (f : H1 d L) (φ : sector d L n) :
    creS n (c • f) φ = c • creS n f φ := by
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, coe_creS, coe_creS, alt_apply, alt_apply, smul_comm c, Finset.smul_sum (r := c)]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [ins_smul_left, smul_comm]

/-- The creation operator is additive in its argument. -/
theorem creation_add (f g : H1 d L) :
    (annihilation (f + g)).adjoint = (annihilation f).adjoint + (annihilation g).adjoint := by
  refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => ?_)
  change _ = (annihilation f).adjoint Ψ n + (annihilation g).adjoint Ψ n
  cases n with
  | zero => rw [creation_zero, creation_zero, creation_zero, add_zero]
  | succ n => rw [creation_succ, creation_succ, creation_succ, creS_add_left]

/-- The creation operator is homogeneous in its argument. -/
theorem creation_smul (c : ℂ) (f : H1 d L) :
    (annihilation (c • f)).adjoint = c • (annihilation f).adjoint := by
  refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => ?_)
  change _ = c • (annihilation f).adjoint Ψ n
  cases n with
  | zero => rw [creation_zero, creation_zero, smul_zero]
  | succ n => rw [creation_succ, creation_succ, creS_smul_left]

/-- The annihilation operator is additive in its argument. -/
theorem annihilation_add (f g : H1 d L) :
    annihilation (f + g) = annihilation f + annihilation g := by
  rw [← ContinuousLinearMap.adjoint_adjoint (annihilation (f + g)), creation_add, map_add,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint]

/-- The annihilation operator is antilinear in its argument. -/
theorem annihilation_smul (c : ℂ) (f : H1 d L) :
    annihilation (c • f) = conj c • annihilation f := by
  rw [← ContinuousLinearMap.adjoint_adjoint (annihilation (c • f)), creation_smul, map_smulₛₗ,
    ContinuousLinearMap.adjoint_adjoint]

/-- `Tr(Γ a(f)* a(g))`. -/
@[expose] noncomputable def twoPt (Γ : DensityMatrix d L) (g f : H1 d L) : ℂ :=
  ev Γ ((annihilation f).adjoint ∘L annihilation g)

theorem isOneParticle_iff (Γ : DensityMatrix d L) (γ : H1 d L →L[ℂ] H1 d L) :
    IsOneParticle Γ γ ↔ ∀ f g, ⟪g, γ f⟫_ℂ = twoPt Γ g f := Iff.rfl

theorem norm_twoPt_le (Γ : DensityMatrix d L) (g f : H1 d L) :
    ‖twoPt Γ g f‖ ≤ 1 * ‖g‖ * ‖f‖ := by
  refine (norm_ev_le Γ _).trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  have h : ‖(annihilation f).adjoint‖ ≤ ‖f‖ := by
    rw [LinearIsometryEquiv.norm_map]; exact norm_annihilation_le f
  rw [one_mul, mul_comm]
  exact mul_le_mul (norm_annihilation_le g) h (norm_nonneg _) (norm_nonneg _)

/-- `(g, f) ↦ Tr(Γ a(f)* a(g))` as a bounded sesquilinear form. -/
noncomputable def twoPtCLM (Γ : DensityMatrix d L) : H1 d L →L⋆[ℂ] H1 d L →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (twoPt Γ)
    (fun g g' f => by rw [twoPt, annihilation_add, ContinuousLinearMap.comp_add, ev_add]; rfl)
    (fun c g f => by rw [twoPt, annihilation_smul, ContinuousLinearMap.comp_smul, ev_smul]; rfl)
    (fun g f f' => by rw [twoPt, creation_add, ContinuousLinearMap.add_comp, ev_add]; rfl)
    (fun c g f => by rw [twoPt, creation_smul, ContinuousLinearMap.smul_comp, ev_smul]; rfl))
    1 (norm_twoPt_le Γ)

theorem exists_oneParticle (Γ : DensityMatrix d L) :
    ∃ γ : H1 d L →L[ℂ] H1 d L, IsOneParticle Γ γ := by
  refine ⟨(InnerProductSpace.continuousLinearMapOfBilin (twoPtCLM Γ)).adjoint, fun f g => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

theorem oneParticle_unique {Γ : DensityMatrix d L} {γ γ' : H1 d L →L[ℂ] H1 d L}
    (h : IsOneParticle Γ γ) (h' : IsOneParticle Γ γ') : γ = γ' :=
  ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun g => (h f g).trans (h' f g).symm

/-- `Tr(Γ a(f)* a(f)) ≥ 0`. -/
theorem twoPt_self (Γ : DensityMatrix d L) (f : H1 d L) : ∃ r : ℝ, 0 ≤ r ∧ twoPt Γ f f = r :=
  ⟨_, ENNReal.toReal_nonneg, ev_adjoint_comp_self Γ (annihilation f)⟩

/-- `Tr(Γ a(f)* a(f)) = ‖f‖² - Tr(Γ a(f) a(f)*)`. -/
theorem norm_sq_sub_twoPt_self (Γ : DensityMatrix d L) (f : H1 d L) :
    ∃ r : ℝ, 0 ≤ r ∧ ⟪f, f⟫_ℂ - twoPt Γ f f = r := by
  refine ⟨((annihilation f).adjoint ∘L Γ.op ∘L
    ((annihilation f).adjoint).adjoint).positiveTrace.toReal, ENNReal.toReal_nonneg, ?_⟩
  have h := ev_adjoint_comp_self Γ (annihilation f).adjoint
  rw [← h, ContinuousLinearMap.adjoint_adjoint, ← mul_one ⟪f, f⟫_ℂ, ← ev_one Γ, ← ev_smul, ← car f f, ev_add, twoPt, add_sub_cancel_right]

/-- `0 ≤ γ`. -/
theorem oneParticle_isPositive {Γ : DensityMatrix d L} {γ : H1 d L →L[ℂ] H1 d L}
    (h : IsOneParticle Γ γ) : γ.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro f
  obtain ⟨r, hr, e⟩ := twoPt_self Γ f
  have h1 : ⟪γ f, f⟫_ℂ = r := by
    rw [← inner_conj_symm, h f f]
    exact (congrArg _ e).trans (Complex.conj_ofReal r)
  rw [h1]
  exact ⟨by simp, by simpa using hr⟩

/-- `γ ≤ 1`. -/
theorem one_sub_oneParticle_isPositive {Γ : DensityMatrix d L} {γ : H1 d L →L[ℂ] H1 d L}
    (h : IsOneParticle Γ γ) : (1 - γ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro f
  obtain ⟨r, hr, e⟩ := norm_sq_sub_twoPt_self Γ f
  have h1 : ⟪(1 - γ) f, f⟫_ℂ = r := by
    have h2 : (1 - γ) f = f - γ f := rfl
    rw [← inner_conj_symm, h2, inner_sub_right, h f f]
    exact (congrArg _ e).trans (Complex.conj_ofReal r)
  rw [h1]
  exact ⟨by simp, by simpa using hr⟩

end NYMomentum.I

end
