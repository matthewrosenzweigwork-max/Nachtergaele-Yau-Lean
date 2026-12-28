module

public import NYMomentum.Defs.InteractionMulAt
public import NYMomentum.Lib.E.TwoPoint

/-!
# The operators of the pair term and the third-particle term

Both terms are integrals over the position `z` of a distinguished particle and over the translation
`y` of the expectation of an operator that contains the field `a(h)` of the distinguished particle
once or twice. Replacing `h` by `h'` changes the expectation by an amount controlled by the
two-point function of `h - h'`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- The quadratic form `Tr(Γ X* X)`. -/
def qf (Γ : DensityMatrix d L) (X : Op d L) : ℝ := (st Γ (X.adjoint ∘L X)).re

/-- A density matrix is a countable mixture of vector states. -/
theorem exists_vec (Γ : DensityMatrix d L) :
    ∃ (ι : Type) (_ : Countable ι) (v : ι → Fock d L), HasSum (fun i => ‖v i‖ ^ 2) 1 ∧
      ∀ X : Op d L, HasSum (fun i => ⟪v i, X (v i)⟫_ℂ) (st Γ X) :=
  exists_vectors Γ.pos Γ.trace_one

/-- The quadratic form in terms of vectors. -/
theorem hasSum_qf {Γ : DensityMatrix d L} {ι : Type} {v : ι → Fock d L}
    (hv : ∀ X : Op d L, HasSum (fun i => ⟪v i, X (v i)⟫_ℂ) (st Γ X)) (X : Op d L) :
    HasSum (fun i => ‖X (v i)‖ ^ 2) (qf Γ X) := by
  have h := Complex.hasSum_re (hv (X.adjoint ∘L X))
  refine h.congr_fun fun i => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The quadratic form is nonnegative. -/
theorem qf_nonneg (Γ : DensityMatrix d L) (X : Op d L) : 0 ≤ qf Γ X := by
  obtain ⟨ι, _, v, -, hv⟩ := exists_vec Γ
  exact (hasSum_qf hv X).nonneg fun i => by positivity

/-- The quadratic form is bounded by the squared norm. -/
theorem qf_le (Γ : DensityMatrix d L) (X : Op d L) : qf Γ X ≤ ‖X‖ ^ 2 := by
  obtain ⟨ι, _, v, h1, hv⟩ := exists_vec Γ
  have h2 := h1.mul_left (‖X‖ ^ 2)
  rw [mul_one] at h2
  refine hasSum_le (fun i => ?_) (hasSum_qf hv X) h2
  rw [← mul_pow]
  gcongr
  exact X.le_opNorm _

/-- Bounded factors on the left. -/
theorem qf_comp_le (Γ : DensityMatrix d L) (B X : Op d L) : qf Γ (B ∘L X) ≤ ‖B‖ ^ 2 * qf Γ X := by
  obtain ⟨ι, _, v, -, hv⟩ := exists_vec Γ
  refine hasSum_le (fun i => ?_) (hasSum_qf hv (B ∘L X)) ((hasSum_qf hv X).mul_left _)
  rw [← mul_pow, ContinuousLinearMap.comp_apply]
  gcongr
  exact B.le_opNorm _

/-- The Cauchy-Schwarz inequality for a state, in linearized form. -/
theorem norm_st_adjoint_comp_le (Γ : DensityMatrix d L) (X Y : Op d L) {δ : ℝ} (hδ : 0 < δ) :
    ‖st Γ (X.adjoint ∘L Y)‖ ≤ δ / 2 * qf Γ X + δ⁻¹ / 2 * qf Γ Y := by
  obtain ⟨ι, _, v, -, hv⟩ := exists_vec Γ
  rw [← (hv (X.adjoint ∘L Y)).tsum_eq]
  refine tsum_of_norm_bounded (((hasSum_qf hv X).mul_left (δ / 2)).add
    ((hasSum_qf hv Y).mul_left (δ⁻¹ / 2))) fun i => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  refine (norm_inner_le_norm _ _).trans ?_
  have h : 0 ≤ (δ * ‖X (v i)‖ - ‖Y (v i)‖) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ δ⁻¹ / 2 * (δ * ‖X (v i)‖ - ‖Y (v i)‖) ^ 2 := by positivity
  have h3 : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
  linear_combination h2 + (δ / 2 * ‖X (v i)‖ ^ 2 - ‖X (v i)‖ * ‖Y (v i)‖) * h3

/-- The translated field with argument in `L²(Λ)`. -/
def ah (y : Torus d L) (h : H1 d L) : Op d L := annihilation (trn y h)

/-- `a(g₂) a(g₁)`, translated. -/
def GG (L : ℝ) [Fact (0 < L)] (g₁ g₂ : Cc d) (y : Torus d L) : Op d L :=
  fld L y (ccLp g₂) ∘L fld L y (ccLp g₁)

/-- The bounded factor in the pair term. -/
def Mp (L : ℝ) [Fact (0 < L)] (W : Interaction d R) (f₁ f₂ : Cc d) (z : Space d)
    (y : Torus d L) : Op d L := conj (f₁.1 z) • fld L y (ccLp (W.mulAt z f₂))

/-- The bounded factor in the third-particle term. -/
def Mt (L : ℝ) [Fact (0 < L)] (W : Interaction d R) (f₁ f₂ : Cc d) (z : Space d)
    (y : Torus d L) : Op d L :=
  fld L y (ccLp f₂) ∘L fld L y (ccLp (W.mulAt z f₁)) +
    fld L y (ccLp (W.mulAt z f₂)) ∘L fld L y (ccLp f₁)

/-- The sum of the pair term and the third-particle term at the position `z`, with the field of the
distinguished particle smeared by `h`. -/
def opPT (L : ℝ) [Fact (0 < L)] (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (z : Space d)
    (y : Torus d L) (h : H1 d L) : Op d L :=
  (GG L g₁ g₂ y).adjoint ∘L (Mp L W f₁ f₂ z y ∘L ah y h) +
    (GG L g₁ g₂ y ∘L ah y h).adjoint ∘L (Mt L W f₁ f₂ z y ∘L ah y h)

/-- The translated field is additive. -/
theorem ah_sub (y : Torus d L) (h h' : H1 d L) : ah y (h - h') = ah y h - ah y h' := by
  rw [ah, map_sub]
  exact (annL d L).map_sub _ _

/-- The interaction is bounded. -/
theorem exists_bound_W (W : Interaction d R) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |W.toFun x| ≤ B := by
  obtain ⟨B, hB⟩ := W.continuous'.bounded_above_of_compact_support
    (A.hasCompactSupport_interaction W)
  exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩

/-- Pointwise formula for `ccLp`. -/
theorem ccLp_ae (f : Cc d) : (ccLp f : Space d → ℂ) =ᵐ[volume] f.1 :=
  MemLp.coeFn_toLp (f.2.1.memLp_of_hasCompactSupport (μ := volume) (p := 2) f.2.2)

/-- Multiplication by the translated interaction is bounded in `L²`. -/
theorem norm_ccLp_mulAt_le (W : Interaction d R) {B : ℝ} (hB : ∀ x, |W.toFun x| ≤ B) (z : Space d)
    (f : Cc d) : ‖ccLp (W.mulAt z f)‖ ≤ B * ‖ccLp f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [ccLp_ae (W.mulAt z f), ccLp_ae f] with x h1 h2
  rw [h1, h2]
  change ‖(W.toFun (x - z) : ℂ) * f.1 x‖ ≤ _
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

/-- The bounded factors are bounded uniformly in the volume and the positions. -/
theorem exists_bound_factors (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (L : ℝ) [Fact (0 < L)] (z : Space d) (y : Torus d L),
      ‖GG L g₁ g₂ y‖ ≤ C ∧ ‖Mp L W f₁ f₂ z y‖ ≤ C ∧ ‖Mt L W f₁ f₂ z y‖ ≤ C := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_W W
  obtain ⟨F, hF⟩ := f₁.2.1.bounded_above_of_compact_support f₁.2.2
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  refine ⟨‖ccLp g₂‖ * ‖ccLp g₁‖ + F * (B * ‖ccLp f₂‖) + (‖ccLp f₂‖ * (B * ‖ccLp f₁‖) +
    B * ‖ccLp f₂‖ * ‖ccLp f₁‖), by positivity, fun L _ z y => ⟨?_, ?_, ?_⟩⟩
  · have h : ‖GG L g₁ g₂ y‖ ≤ ‖ccLp g₂‖ * ‖ccLp g₁‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_fld_le y _) (norm_fld_le y _)
        (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _))
    have h1 : 0 ≤ F * (B * ‖ccLp f₂‖) := by positivity
    have h2 : 0 ≤ ‖ccLp f₂‖ * (B * ‖ccLp f₁‖) + B * ‖ccLp f₂‖ * ‖ccLp f₁‖ := by positivity
    linarith
  · have h : ‖Mp L W f₁ f₂ z y‖ ≤ F * (B * ‖ccLp f₂‖) := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [RCLike.norm_conj]
      exact mul_le_mul (hF z) ((norm_fld_le y _).trans (norm_ccLp_mulAt_le W hB z f₂))
        (ContinuousLinearMap.opNorm_nonneg _) hF0
    have h1 : 0 ≤ ‖ccLp g₂‖ * ‖ccLp g₁‖ := by positivity
    have h2 : 0 ≤ ‖ccLp f₂‖ * (B * ‖ccLp f₁‖) + B * ‖ccLp f₂‖ * ‖ccLp f₁‖ := by positivity
    linarith
  · have h : ‖Mt L W f₁ f₂ z y‖ ≤ ‖ccLp f₂‖ * (B * ‖ccLp f₁‖) + B * ‖ccLp f₂‖ * ‖ccLp f₁‖ := by
      refine (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_fld_le y _)
          ((norm_fld_le y _).trans (norm_ccLp_mulAt_le W hB z f₁))
          (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _))
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
          ((norm_fld_le y _).trans (norm_ccLp_mulAt_le W hB z f₂)) (norm_fld_le y _)
          (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
    have h1 : 0 ≤ F * (B * ‖ccLp f₂‖) := by positivity
    have h2 : 0 ≤ ‖ccLp g₂‖ * ‖ccLp g₁‖ := by positivity
    linarith

/-- The algebraic identity behind `norm_st_opPT_sub_le`, in a general Hilbert space. -/
theorem sub_eq_adjoint_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (G M N A A' : H →L[ℂ] H) :
    (G.adjoint ∘L (M ∘L A) + (G ∘L A).adjoint ∘L (N ∘L A)) -
      (G.adjoint ∘L (M ∘L A') + (G ∘L A').adjoint ∘L (N ∘L A')) =
      (M.adjoint ∘L G).adjoint ∘L (A - A') + ((N.adjoint ∘L G) ∘L A).adjoint ∘L (A - A') +
        (A - A').adjoint ∘L ((G.adjoint ∘L N) ∘L A') := by
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, map_sub,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc]
  abel

/-- **Changing the smearing of the distinguished particle.** -/
theorem norm_st_opPT_sub_le (Γ : DensityMatrix d L) (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d)
    {C : ℝ} (z : Space d) (y : Torus d L)
    (hC : ‖GG L g₁ g₂ y‖ ≤ C ∧ ‖Mp L W f₁ f₂ z y‖ ≤ C ∧ ‖Mt L W f₁ f₂ z y‖ ≤ C)
    (h h' : H1 d L) {δ : ℝ} (hδ : 0 < δ) :
    ‖st Γ (opPT L W f₁ f₂ g₁ g₂ z y h) - st Γ (opPT L W f₁ f₂ g₁ g₂ z y h')‖ ≤
      ((C * C) ^ 2 + 2) * (δ + δ * (qf Γ (ah y h) + qf Γ (ah y h')) +
        δ⁻¹ * qf Γ (ah y (h - h'))) := by
  obtain ⟨h1, h2, h3⟩ := hC
  have hC0 : 0 ≤ C := (ContinuousLinearMap.opNorm_nonneg _).trans h1
  set G := GG L g₁ g₂ y
  set M := Mp L W f₁ f₂ z y
  set N := Mt L W f₁ f₂ z y
  set A := ah y h
  set A' := ah y h'
  have hD : ah y (h - h') = A - A' := ah_sub y h h'
  rw [hD]
  set D := A - A' with hDdef
  have e : opPT L W f₁ f₂ g₁ g₂ z y h - opPT L W f₁ f₂ g₁ g₂ z y h' =
      (M.adjoint ∘L G).adjoint ∘L D + ((N.adjoint ∘L G) ∘L A).adjoint ∘L D +
        D.adjoint ∘L ((G.adjoint ∘L N) ∘L A') := by
    rw [opPT, opPT, hDdef]
    exact sub_eq_adjoint_comp G M N A A'
  have b1 : ‖M.adjoint ∘L G‖ ≤ C * C := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul h2 h1 (ContinuousLinearMap.opNorm_nonneg _) hC0
  have b2 : ‖N.adjoint ∘L G‖ ≤ C * C := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul h3 h1 (ContinuousLinearMap.opNorm_nonneg _) hC0
  have b3 : ‖G.adjoint ∘L N‖ ≤ C * C := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul h1 h3 (ContinuousLinearMap.opNorm_nonneg _) hC0
  have hδ' : 0 < δ⁻¹ := inv_pos.2 hδ
  have c1 := norm_st_adjoint_comp_le Γ (M.adjoint ∘L G) D hδ
  have c2 := norm_st_adjoint_comp_le Γ ((N.adjoint ∘L G) ∘L A) D hδ
  have c3 := norm_st_adjoint_comp_le Γ D ((G.adjoint ∘L N) ∘L A') hδ'
  rw [inv_inv] at c3
  have d1 : qf Γ (M.adjoint ∘L G) ≤ (C * C) ^ 2 :=
    (qf_le Γ _).trans (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) b1 2)
  have qA := qf_nonneg Γ A
  have qA' := qf_nonneg Γ A'
  have qD := qf_nonneg Γ D
  have d2 : qf Γ ((N.adjoint ∘L G) ∘L A) ≤ (C * C) ^ 2 * qf Γ A :=
    (qf_comp_le Γ _ _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) b2 2) qA)
  have d3 : qf Γ ((G.adjoint ∘L N) ∘L A') ≤ (C * C) ^ 2 * qf Γ A' :=
    (qf_comp_le Γ _ _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) b3 2) qA')
  rw [← map_sub, e, map_add, map_add]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add c1 c2))
    c3).trans ?_)
  set K := (C * C) ^ 2
  have hK : 0 ≤ K := by positivity
  have e1 : δ / 2 * qf Γ (M.adjoint ∘L G) ≤ δ / 2 * K := by gcongr
  have e2 : δ / 2 * qf Γ ((N.adjoint ∘L G) ∘L A) ≤ δ / 2 * (K * qf Γ A) := by gcongr
  have e3 : δ / 2 * qf Γ ((G.adjoint ∘L N) ∘L A') ≤ δ / 2 * (K * qf Γ A') := by gcongr
  have p1 : 0 ≤ δ * K := by positivity
  have p2 : 0 ≤ δ * K * qf Γ A := by positivity
  have p3 : 0 ≤ δ * K * qf Γ A' := by positivity
  have p4 : 0 ≤ δ * qf Γ A := by positivity
  have p5 : 0 ≤ δ * qf Γ A' := by positivity
  have p6 : 0 ≤ δ⁻¹ * qf Γ D := by positivity
  have p7 : 0 ≤ K * (δ⁻¹ * qf Γ D) := by positivity
  linarith

end NYMomentum.E

end
