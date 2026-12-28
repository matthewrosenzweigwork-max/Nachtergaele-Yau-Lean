module

public import NYMomentum.Lib.C.FormSpace
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic

/-!
# The self-adjoint operator of the local form

`localForm` is a bounded Hermitian form on `H1 d L n`, coercive after a constant shift. The first
representation theorem gives a self-adjoint operator `formOp`, and `localGraph` is its graph.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- The local form is bounded on `H¹`. -/
theorem exists_norm_localForm_le (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ C : ℝ, ∀ (f g : L2 d L n) (Df Dg : Fin n → Fin d → L2 d L n) (a b : ℝ), ‖f‖ ≤ a →
      (∀ j i, ‖Df j i‖ ≤ a) → ‖g‖ ≤ b → (∀ j i, ‖Dg j i‖ ≤ b) →
        ‖localForm W m f g Df Dg‖ ≤ C * a * b := by
  obtain ⟨C, hC⟩ := m.bdd
  obtain ⟨CW, -, hW⟩ := exists_periodic_bound W L
  set CV := |∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, C * CW|
  refine ⟨(1 / 2) * (n * (d * |C|)) + (1 / 2) * (n * (d * (2 * |C|))) + n * |C| + CV,
    fun f g Df Dg a b hf hDf hg hDg => ?_⟩
  have ha : 0 ≤ a := (norm_nonneg f).trans hf
  have key {s : Config d L n → ℝ} {B : ℝ} (hs : ∀ᵐ X, |s X| ≤ B) (u v : L2 d L n) (hu : ‖u‖ ≤ a)
      (hv : ‖v‖ ≤ b) : ‖⟪u, mulOp s v⟫_ℂ‖ ≤ |B| * (a * b) :=
    (norm_inner_mulOp_le hs u v).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hu hv (norm_nonneg _) ha) (abs_nonneg _))
  have h1 : ‖∑ j, ∑ i, ⟪Df j i, mulOp (symB m j) (Dg j i)⟫_ℂ‖ ≤ n * (d * |C|) * (a * b) := by
    calc _ ≤ ∑ _j : Fin n, ∑ _i : Fin d, |C| * (a * b) :=
          norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun i _ =>
            key (symB_bound m hC j) _ _ (hDf j i) (hDg j i)
      _ = _ := by simp; ring
  have h2 : ‖∑ j, ∑ i, (⟪f, mulOp (symX m j i) (Dg j i)⟫_ℂ + ⟪Df j i, mulOp (symX m j i) g⟫_ℂ)‖ ≤
      n * (d * (2 * |C|)) * (a * b) := by
    calc _ ≤ ∑ _j : Fin n, ∑ _i : Fin d, 2 * |C| * (a * b) :=
          norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun i _ => by
            have k1 := key (symX_bound m hC j i) _ _ hf (hDg j i)
            have k2 := key (symX_bound m hC j i) _ _ (hDf j i) hg
            exact (norm_add_le _ _).trans (by linarith)
      _ = _ := by simp; ring
  have h3 : ‖∑ j, ⟪f, mulOp (symZ m j) g⟫_ℂ‖ ≤ n * |C| * (a * b) := by
    calc _ ≤ ∑ _j : Fin n, |C| * (a * b) :=
          norm_sum_le_of_le _ fun j _ => key (symZ_bound m hC j) _ _ hf hg
      _ = _ := by simp; ring
  have h4 := key (symV_bound (n := n) m hC W hW) _ _ hf hg
  have hhalf (z : ℂ) : ‖(1 / 2 : ℂ) * z‖ = 1 / 2 * ‖z‖ := by rw [norm_mul]; norm_num
  rw [localForm_eq]
  refine (norm_add_le _ _).trans ((add_le_add_left ((norm_sub_le _ _).trans
    (add_le_add_left (norm_sub_le _ _) _)) _).trans ?_)
  rw [hhalf, hhalf]
  linarith

/-- The local form on `H¹`. -/
def pairForm (W : Interaction d R) (m : Multipliers d L βs) (u v : HOne d L n) : ℂ :=
  localForm W m (inclH1 d L n u : L2 d L n) (inclH1 d L n v : L2 d L n)
    (fun j i => momH1 d L n j i u) (fun j i => momH1 d L n j i v)

theorem pairForm_conj (W : Interaction d R) (m : Multipliers d L βs) (u v : HOne d L n) :
    conj (pairForm W m u v) = pairForm W m v u := localForm_conj W m _ _ _ _

theorem pairForm_add_right (W : Interaction d R) (m : Multipliers d L βs) (u v v' : HOne d L n) :
    pairForm W m u (v + v') = pairForm W m u v + pairForm W m u v' := by
  unfold pairForm
  rw [← localForm_add_right, map_add]
  congr 1

theorem pairForm_smul_right (W : Interaction d R) (m : Multipliers d L βs) (c : ℂ)
    (u v : HOne d L n) : pairForm W m u (c • v) = c * pairForm W m u v := by
  unfold pairForm
  rw [← localForm_smul_right, map_smul]
  congr 1

theorem pairForm_add_left (W : Interaction d R) (m : Multipliers d L βs) (u u' v : HOne d L n) :
    pairForm W m (u + u') v = pairForm W m u v + pairForm W m u' v := by
  rw [← pairForm_conj, pairForm_add_right, map_add, pairForm_conj, pairForm_conj]

theorem pairForm_smul_left (W : Interaction d R) (m : Multipliers d L βs) (c : ℂ)
    (u v : HOne d L n) : pairForm W m (c • u) v = conj c * pairForm W m u v := by
  rw [← pairForm_conj, pairForm_smul_right, map_mul, pairForm_conj]

theorem exists_norm_pairForm_le (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ C : ℝ, ∀ u v : HOne d L n, ‖pairForm W m u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC⟩ := exists_norm_localForm_le W m n
  exact ⟨C, fun u v => hC _ _ _ _ _ _ (norm_inclH1_le u) (norm_momH1_le u) (norm_inclH1_le v)
    (norm_momH1_le v)⟩

/-- The local form as a sesquilinear map on `H¹`. -/
def formLin (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    HOne d L n →ₗ⋆[ℂ] HOne d L n →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (pairForm W m) (pairForm_add_left W m)
    (pairForm_smul_left W m) (pairForm_add_right W m) (pairForm_smul_right W m)

/-- The local form as a bounded sesquilinear form on `H¹`. -/
def formCLM (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    HOne d L n →L⋆[ℂ] HOne d L n →L[ℂ] ℂ :=
  (formLin W m n).mkContinuousOfExistsBound₂ (exists_norm_pairForm_le W m n)

theorem formCLM_apply (W : Interaction d R) (m : Multipliers d L βs) (u v : HOne d L n) :
    formCLM W m n u v = pairForm W m u v := rfl

/-- The operator represented by the local form. -/
def formOp (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    sector d L n →ₗ.[ℂ] sector d L n :=
  ContinuousLinearMap.closedFormOperator (inclH1 d L n) inclH1_injective denseRange_inclH1
    (formCLM W m n)

/-- Coercivity of the local form after a shift, as invertibility of the shifted form. -/
theorem exists_isUnit_shift (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ s : ℝ, IsUnit (InnerProductSpace.continuousLinearMapOfBilin
      (ContinuousLinearMap.shiftedForm (inclH1 d L n) (formCLM W m n) s)) := by
  obtain ⟨c, hc, s, _, h⟩ := exists_form_equiv hβ W m n
  refine ⟨s, ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_shiftedForm _ hc le_rfl
    fun u => ?_⟩
  have := (h (inclH1 d L n u : L2 d L n) (fun j i => momH1 d L n j i u)).1
  rwa [← norm_sq_HOne] at this

/-- The operator of the local form is self-adjoint. -/
theorem isSelfAdjoint_formOp (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    IsSelfAdjoint (formOp W m n) := by
  obtain ⟨s, hs⟩ := exists_isUnit_shift hβ W m n
  exact ContinuousLinearMap.isSelfAdjoint_closedFormOperator _ _ _ _
    (fun u v => (pairForm_conj W m v u).symm) hs

/-- `localGraph` is the graph of the operator of the local form. -/
theorem graph_formOp (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    (formOp W m n).graph = localGraph W m n := by
  ext ⟨ψ, g⟩
  rw [formOp, ContinuousLinearMap.mem_graph_closedFormOperator_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    have hu' : inclH1 d L n u = ψ := hu
    subst hu'
    refine ⟨fun j i => momH1 d L n j i u, isMomentum_momH1 u, fun φ Dφ hφ => ?_⟩
    obtain ⟨v, rfl, rfl⟩ := exists_HOne φ Dφ hφ
    have := congrArg conj (h v)
    rw [formCLM_apply, pairForm_conj, inner_conj_symm] at this
    exact this
  · rintro ⟨D, hD, h⟩
    obtain ⟨u, rfl, rfl⟩ := exists_HOne ψ D hD
    refine ⟨u, rfl, fun v => ?_⟩
    have := congrArg conj (h (inclH1 d L n v) _ (isMomentum_momH1 v))
    rw [localForm_conj, inner_conj_symm] at this
    exact this

/-- `localK` is the operator of the local form. -/
theorem localK_eq_formOp (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    localK W m n = formOp W m n := by
  refine LinearPMap.eq_of_eq_graph ?_
  rw [localK, ← graph_formOp]
  exact Submodule.toLinearPMap_graph_eq _ fun x hx h0 => (formOp W m n).graph_fst_eq_zero_snd hx h0

end NYMomentum.C

end
