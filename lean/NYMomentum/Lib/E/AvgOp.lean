module

public import NYMomentum.Defs.KinTerm
public import NYMomentum.Defs.PairFn
public import NYMomentum.Lib.E.Terms
public import NYMomentum.Lib.E.TraceState

/-!
# The operators of the pair function and of the mollified terms

The pair function, the kinetic term and the mollified interaction terms are expectations of bounded
operators on Fock space.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

/-- The average of a continuous family of operators over a compact set. -/
theorem exists_avgOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] {K : Set Y}
    (hK : IsCompact K) {X : Y → H →L[ℂ] H} (hX : Continuous X) :
    ∃ P : H →L[ℂ] H, ∀ τ : (H →L[ℂ] H) →L[ℂ] ℂ, τ P = ∫ y in K, τ (X y) ∂μ :=
  ⟨∫ y in K, X y ∂μ, fun τ =>
    (τ.integral_comp_comm (hX.continuousOn.integrableOn_compact hK)).symm⟩

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- The matrix element as a functional on the operators. -/
def matF (u v : Fock d L) : Op d L →L[ℂ] ℂ :=
  (innerSL ℂ u) ∘L (ContinuousLinearMap.apply ℂ (Fock d L) v)

/-- `matF` applied. -/
theorem matF_apply (u v : Fock d L) (X : Op d L) : matF u v X = ⟪u, X v⟫_ℂ := rfl

/-- Existence of the operator of the pair function. -/
theorem exists_pOp (L : ℝ) [Fact (0 < L)] (f₁ f₂ g₁ g₂ : Cc d) :
    ∃ P : Op d L, ∀ τ : Op d L →L[ℂ] ℂ,
      τ P = ∫ y, τ ((GG L g₁ g₂ y).adjoint ∘L GG L f₁ f₂ y) ∂nvol d L := by
  have hc : Continuous fun y : Torus d L => (GG L g₁ g₂ y).adjoint ∘L GG L f₁ f₂ y := by
    have h : ∀ f g : Cc d, Continuous fun y : Torus d L => GG L f g y := fun f g =>
      (continuous_fld _).clm_comp (continuous_fld _)
    exact (Continuous.adj (h g₁ g₂)).clm_comp (h f₁ f₂)
  obtain ⟨P, hP⟩ := exists_avgOp (nvol d L) isCompact_univ hc
  exact ⟨P, fun τ => by rw [hP τ, Measure.restrict_univ]⟩

/-- The operator of the pair function. -/
def pOp (L : ℝ) [Fact (0 < L)] (f₁ f₂ g₁ g₂ : Cc d) : Op d L := (exists_pOp L f₁ f₂ g₁ g₂).choose

/-- Functionals of `pOp`. -/
theorem apply_pOp (f₁ f₂ g₁ g₂ : Cc d) (τ : Op d L →L[ℂ] ℂ) : τ (pOp L f₁ f₂ g₁ g₂) =
    ∫ y, τ ((GG L g₁ g₂ y).adjoint ∘L GG L f₁ f₂ y) ∂nvol d L :=
  (exists_pOp L f₁ f₂ g₁ g₂).choose_spec τ

/-- A product of four letters, in a general Hilbert space. -/
theorem adjoint_comp_comp_eq_prod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A B C D : H →L[ℂ] H) :
    (A ∘L B).adjoint ∘L (C ∘L D) = [B.adjoint, A.adjoint, C, D].prod := by
  simp only [List.prod_cons, List.prod_nil, mul_one, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

/-- A letter with a star. -/
theorem lett_true (y : Torus d L) (f : OneP d) : lett L y (true, f) = (fld L y f).adjoint := by
  rw [lett, ite_eq_left rfl]

/-- A letter without a star. -/
theorem lett_false (y : Torus d L) (f : OneP d) : lett L y (false, f) = fld L y f := by
  rw [lett, ite_eq_right Bool.false_ne_true]

/-- The product of the four letters of the pair function. -/
theorem adjoint_GG_comp_GG (y : Torus d L) (f₁ f₂ g₁ g₂ : Cc d) :
    (GG L g₁ g₂ y).adjoint ∘L GG L f₁ f₂ y =
      ([(true, g₁), (true, g₂), (false, f₂), (false, f₁)].map (letterOp L y)).prod := by
  rw [prod_letterOp_eq, GG, GG]
  simp only [List.map_cons, List.map_nil, lett_true, lett_false]
  exact adjoint_comp_comp_eq_prod _ _ _ _

/-- **The pair function is the expectation of `pOp`.** -/
theorem st_pOp (Γ : DensityMatrix d L) (f₁ f₂ g₁ g₂ : Cc d) :
    st Γ (pOp L f₁ f₂ g₁ g₂) = pairFn Γ.avgWord f₁ f₂ g₁ g₂ := by
  rw [apply_pOp, pairFn, avgWord_eq]
  simp only [adjoint_GG_comp_GG]

/-- Matrix elements of `pOp`. -/
theorem inner_pOp (f₁ f₂ g₁ g₂ : Cc d) (u v : Fock d L) :
    ⟪u, pOp L f₁ f₂ g₁ g₂ v⟫_ℂ = ∫ y, ⟪GG L g₁ g₂ y u, GG L f₁ f₂ y v⟫_ℂ ∂nvol d L := by
  rw [← matF_apply, apply_pOp]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [matF_apply]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

/-- The operator of the kinetic term. -/
def kOp (L : ℝ) [Fact (0 < L)] (f₁ f₂ g₁ g₂ : CcSmooth d) : Op d L :=
  (1 / 2 : ℂ) • (-pOp L f₁.lap f₂.toCc g₁.toCc g₂.toCc - pOp L f₁.toCc f₂.lap g₁.toCc g₂.toCc
    + pOp L f₁.toCc f₂.toCc g₁.lap g₂.toCc + pOp L f₁.toCc f₂.toCc g₁.toCc g₂.lap)

/-- **The kinetic term is the expectation of `kOp`.** -/
theorem st_kOp (Γ : DensityMatrix d L) (f₁ f₂ g₁ g₂ : CcSmooth d) :
    st Γ (kOp L f₁ f₂ g₁ g₂) = kinTerm Γ.avgWord f₁ f₂ g₁ g₂ := by
  rw [kOp, map_smul, map_add, map_add, map_sub, map_neg, st_pOp, st_pOp, st_pOp, st_pOp, kinTerm,
    smul_eq_mul]

/-- Existence of the operator of the mollified terms. -/
theorem exists_tOp (L : ℝ) [Fact (0 < L)] (W : Interaction d R) (φ : Mollifier d)
    (η : {η : ℝ // 0 < η}) (f₁ f₂ g₁ g₂ : Cc d) (r : ℝ) :
    ∃ P : Op d L, ∀ τ : Op d L →L[ℂ] ℂ, τ P = ∫ z in Metric.closedBall (0 : Space d) r,
      ∫ y, τ (opPT L W f₁ f₂ g₁ g₂ z y (hη L φ η z)) ∂nvol d L := by
  have hc : Continuous fun p : Space d × Torus d L =>
      opPT L W f₁ f₂ g₁ g₂ p.1 p.2 (hη L φ η p.1) :=
    continuous_opPT W f₁ f₂ g₁ g₂ continuous_fst continuous_snd
      ((continuous_hη φ η).comp continuous_fst)
  have hK : IsCompact (Metric.closedBall (0 : Space d) r ×ˢ (Set.univ : Set (Torus d L))) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨P, hP⟩ := exists_avgOp ((volume : Measure (Space d)).prod (nvol d L)) hK hc
  refine ⟨P, fun τ => ?_⟩
  have hi : IntegrableOn (fun p : Space d × Torus d L =>
      τ (opPT L W f₁ f₂ g₁ g₂ p.1 p.2 (hη L φ η p.1)))
      (Metric.closedBall (0 : Space d) r ×ˢ (Set.univ : Set (Torus d L)))
      ((volume : Measure (Space d)).prod (nvol d L)) :=
    (τ.continuous.comp hc).continuousOn.integrableOn_compact hK
  rw [hP τ, setIntegral_prod _ hi]
  simp only [Measure.restrict_univ]

/-- The operator of the mollified terms. -/
def tOp (L : ℝ) [Fact (0 < L)] (W : Interaction d R) (φ : Mollifier d)
    (η : {η : ℝ // 0 < η}) (f₁ f₂ g₁ g₂ : Cc d) (r : ℝ) : Op d L :=
  (exists_tOp L W φ η f₁ f₂ g₁ g₂ r).choose

/-- Functionals of `tOp`. -/
theorem apply_tOp (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : Cc d) (r : ℝ) (τ : Op d L →L[ℂ] ℂ) : τ (tOp L W φ η f₁ f₂ g₁ g₂ r) =
      ∫ z in Metric.closedBall (0 : Space d) r,
        ∫ y, τ (opPT L W f₁ f₂ g₁ g₂ z y (hη L φ η z)) ∂nvol d L :=
  (exists_tOp L W φ η f₁ f₂ g₁ g₂ r).choose_spec τ

/-- **The mollified terms are the expectation of `tOp`.** -/
theorem st_tOp (Γ : DensityMatrix d L) (W : Interaction d R) (φ : Mollifier d)
    (η : {η : ℝ // 0 < η}) {f₁ f₂ : Cc d} (g₁ g₂ : Cc d) {r : ℝ}
    (hz : ∀ z : Space d, r ≤ ‖z‖ → f₁.1 z = 0 ∧ (W.mulAt z f₁).1 = 0 ∧ (W.mulAt z f₂).1 = 0) :
    st Γ (tOp L W φ η f₁ f₂ g₁ g₂ r) =
      pairTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂ + thirdTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂ := by
  rw [apply_tOp, pair_add_third Γ W φ η g₁ g₂ hz]

/-- The expectation of the adjoint. -/
theorem st_adjoint (Γ : DensityMatrix d L) (X : Op d L) : st Γ X.adjoint = conj (st Γ X) := by
  obtain ⟨ι, _, v, -, hv⟩ := exists_vec Γ
  refine (hv X.adjoint).unique ((Complex.hasSum_conj'.2 (hv X)).congr_fun fun i => ?_)
  rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

end NYMomentum.E

end
