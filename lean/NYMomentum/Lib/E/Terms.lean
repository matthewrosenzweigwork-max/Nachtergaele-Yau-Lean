module

public import NYMomentum.Lib.E.Diagonal
public import NYMomentum.Lib.E.OpCont

/-!
# The terms of the weak equation for averaged word functionals

`pairTerm` and `thirdTerm` of the averaged word functional of a density matrix are integrals over
the position and the translation of expectations of `opPT`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- The mollifier at `z`, restricted to the box. -/
def hη (L : ℝ) [Fact (0 < L)] (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (z : Space d) : H1 d L :=
  resLp d L (ccLp (φ.at η z))

/-- `hη` depends continuously on the centre. -/
theorem continuous_hη (φ : Mollifier d) (η : {η : ℝ // 0 < η}) : Continuous (hη L φ η) :=
  (resLp d L).continuous.comp (continuous_ccLp_at φ η)

/-- The integrand of the pair term is an averaged expectation. -/
theorem pair_word (Γ : DensityMatrix d L) (W : Interaction d R) (φ : Mollifier d)
    (η : {η : ℝ // 0 < η}) (f₁ f₂ g₁ g₂ : Cc d) (z : Space d) :
    conj (f₁.1 z) * Γ.avgWord [(true, g₁), (true, g₂), (false, W.mulAt z f₂), (false, φ.at η z)] =
      ∫ y, st Γ ((GG L g₁ g₂ y).adjoint ∘L (Mp L W f₁ f₂ z y ∘L ah y (hη L φ η z))) ∂nvol d L := by
  rw [avgWord_eq, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e : (GG L g₁ g₂ y).adjoint ∘L (Mp L W f₁ f₂ z y ∘L ah y (hη L φ η z)) =
      conj (f₁.1 z) • (([(true, g₁), (true, g₂), (false, W.mulAt z f₂), (false, φ.at η z)] :
        Word d).map (letterOp L y)).prod := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, letterOp_eq]
    rw [GG, ContinuousLinearMap.adjoint_comp, Mp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul]
    rfl
  change _ = st Γ _
  rw [e, map_smul, smul_eq_mul]

/-- The integrand of the third-particle term is an averaged expectation. -/
theorem third_word (Γ : DensityMatrix d L) (W : Interaction d R) (φ : Mollifier d)
    (η : {η : ℝ // 0 < η}) (f₁ f₂ g₁ g₂ : Cc d) (z : Space d) :
    Γ.avgWord [(true, φ.at η z), (true, g₁), (true, g₂), (false, f₂), (false, W.mulAt z f₁),
        (false, φ.at η z)] +
     Γ.avgWord [(true, φ.at η z), (true, g₁), (true, g₂), (false, W.mulAt z f₂), (false, f₁),
        (false, φ.at η z)] =
      ∫ y, st Γ ((GG L g₁ g₂ y ∘L ah y (hη L φ η z)).adjoint ∘L
        (Mt L W f₁ f₂ z y ∘L ah y (hη L φ η z))) ∂nvol d L := by
  rw [avgWord_eq, avgWord_eq, ← integral_add (integrable_st Γ (continuous_prod_letterOp _))
    (integrable_st Γ (continuous_prod_letterOp _))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e : (GG L g₁ g₂ y ∘L ah y (hη L φ η z)).adjoint ∘L
        (Mt L W f₁ f₂ z y ∘L ah y (hη L φ η z)) =
      (([(true, φ.at η z), (true, g₁), (true, g₂), (false, f₂), (false, W.mulAt z f₁),
        (false, φ.at η z)] : Word d).map (letterOp L y)).prod +
      (([(true, φ.at η z), (true, g₁), (true, g₂), (false, W.mulAt z f₂), (false, f₁),
        (false, φ.at η z)] : Word d).map (letterOp L y)).prod := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, letterOp_eq]
    rw [GG, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, Mt,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    rfl
  change st Γ _ + st Γ _ = st Γ _
  rw [e, map_add]

/-- Averages over the translation depend continuously on a parameter. -/
theorem continuous_avg (Γ : DensityMatrix d L) {X : Space d → Torus d L → Op d L}
    (hX : Continuous (Function.uncurry X)) :
    Continuous fun z => ∫ y, st Γ (X z y) ∂nvol d L := by
  have h := continuous_parametric_integral_of_continuous (μ := nvol d L)
    (f := fun z y => st Γ (X z y)) ((st Γ).continuous.comp hX) isCompact_univ
  simpa only [Measure.restrict_univ] using h

/-- Averages of sums. -/
theorem avg_add (Γ : DensityMatrix d L) {X Y : Torus d L → Op d L} (hX : Continuous X)
    (hY : Continuous Y) : ∫ y, st Γ (X y) ∂nvol d L + ∫ y, st Γ (Y y) ∂nvol d L =
      ∫ y, st Γ (X y + Y y) ∂nvol d L := by
  rw [← integral_add (integrable_st Γ hX) (integrable_st Γ hY)]
  simp_rw [map_add]

/-- The operator of the pair term. -/
def opP (L : ℝ) [Fact (0 < L)] (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : Cc d) (z : Space d) (y : Torus d L) : Op d L :=
  (GG L g₁ g₂ y).adjoint ∘L (Mp L W f₁ f₂ z y ∘L ah y (hη L φ η z))

/-- The operator of the third-particle term. -/
def opT (L : ℝ) [Fact (0 < L)] (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : Cc d) (z : Space d) (y : Torus d L) : Op d L :=
  (GG L g₁ g₂ y ∘L ah y (hη L φ η z)).adjoint ∘L (Mt L W f₁ f₂ z y ∘L ah y (hη L φ η z))

/-- The operator of the pair term is continuous in position and translation. -/
theorem continuous_opP (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : Cc d) :
    Continuous (Function.uncurry (opP L W φ η f₁ f₂ g₁ g₂)) := by
  have hG : Continuous fun p : Space d × Torus d L => GG L g₁ g₂ p.2 :=
    (Continuous.fld continuous_snd continuous_const).clm_comp
      (Continuous.fld continuous_snd continuous_const)
  have hA : Continuous fun p : Space d × Torus d L => ah p.2 (hη L φ η p.1) :=
    Continuous.ah continuous_snd ((continuous_hη φ η).comp continuous_fst)
  have hM : Continuous fun p : Space d × Torus d L => Mp L W f₁ f₂ p.1 p.2 :=
    (Complex.continuous_conj.comp (f₁.2.1.comp continuous_fst)).smul
      (Continuous.fld continuous_snd ((continuous_ccLp_mulAt W f₂).comp continuous_fst))
  exact (Continuous.adj hG).clm_comp (hM.clm_comp hA)

/-- The operator of the third-particle term is continuous in position and translation. -/
theorem continuous_opT (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : Cc d) :
    Continuous (Function.uncurry (opT L W φ η f₁ f₂ g₁ g₂)) := by
  have hG : Continuous fun p : Space d × Torus d L => GG L g₁ g₂ p.2 :=
    (Continuous.fld continuous_snd continuous_const).clm_comp
      (Continuous.fld continuous_snd continuous_const)
  have hA : Continuous fun p : Space d × Torus d L => ah p.2 (hη L φ η p.1) :=
    Continuous.ah continuous_snd ((continuous_hη φ η).comp continuous_fst)
  have hW : ∀ f : Cc d, Continuous fun p : Space d × Torus d L =>
      fld L p.2 (ccLp (W.mulAt p.1 f)) := fun f =>
    Continuous.fld continuous_snd ((continuous_ccLp_mulAt W f).comp continuous_fst)
  have hF : ∀ f : Cc d, Continuous fun p : Space d × Torus d L => fld L p.2 (ccLp f) := fun f =>
    Continuous.fld continuous_snd continuous_const
  have hN : Continuous fun p : Space d × Torus d L => Mt L W f₁ f₂ p.1 p.2 :=
    ((hF f₂).clm_comp (hW f₁)).add ((hW f₂).clm_comp (hF f₁))
  exact (Continuous.adj (hG.clm_comp hA)).clm_comp (hN.clm_comp hA)

/-- `opPT` with the mollifier is the sum of the two operators. -/
theorem opPT_hη (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : Cc d) (z : Space d) (y : Torus d L) :
    opPT L W f₁ f₂ g₁ g₂ z y (hη L φ η z) =
      opP L W φ η f₁ f₂ g₁ g₂ z y + opT L W φ η f₁ f₂ g₁ g₂ z y := rfl

/-- The pair term as an integral over a fixed ball. -/
theorem pairTerm_eq (Γ : DensityMatrix d L) (W : Interaction d R) (φ : Mollifier d)
    (η : {η : ℝ // 0 < η}) {f₁ f₂ : Cc d} (g₁ g₂ : Cc d) {r : ℝ}
    (hz : ∀ z : Space d, r ≤ ‖z‖ → f₁.1 z = 0) :
    pairTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂ = ∫ z in Metric.closedBall (0 : Space d) r,
      ∫ y, st Γ (opP L W φ η f₁ f₂ g₁ g₂ z y) ∂nvol d L := by
  have h1 : pairTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂ =
      ∫ z, ∫ y, st Γ (opP L W φ η f₁ f₂ g₁ g₂ z y) ∂nvol d L :=
    integral_congr_ae (ae_of_all _ fun z => pair_word Γ W φ η f₁ f₂ g₁ g₂ z)
  rw [h1]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => ?_).symm
  have h2 : f₁.1 z = 0 := hz z (by rw [mem_closedBall_zero_iff, not_le] at h; exact h.le)
  have h3 : ∀ y : Torus d L, opP L W φ η f₁ f₂ g₁ g₂ z y = 0 := fun y => by
    rw [opP, Mp, h2, map_zero, zero_smul, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]
  simp only [h3, map_zero, integral_zero]

/-- The third-particle term as an integral over a fixed ball. -/
theorem thirdTerm_eq (Γ : DensityMatrix d L) (W : Interaction d R) (φ : Mollifier d)
    (η : {η : ℝ // 0 < η}) {f₁ f₂ : Cc d} (g₁ g₂ : Cc d) {r : ℝ}
    (hz : ∀ z : Space d, r ≤ ‖z‖ → (W.mulAt z f₁).1 = 0 ∧ (W.mulAt z f₂).1 = 0) :
    thirdTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂ = ∫ z in Metric.closedBall (0 : Space d) r,
      ∫ y, st Γ (opT L W φ η f₁ f₂ g₁ g₂ z y) ∂nvol d L := by
  have h1 : thirdTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂ =
      ∫ z, ∫ y, st Γ (opT L W φ η f₁ f₂ g₁ g₂ z y) ∂nvol d L :=
    integral_congr_ae (ae_of_all _ fun z => third_word Γ W φ η f₁ f₂ g₁ g₂ z)
  rw [h1]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => ?_).symm
  have h2 := hz z (by rw [mem_closedBall_zero_iff, not_le] at h; exact h.le)
  have h3 : ∀ y : Torus d L, opT L W φ η f₁ f₂ g₁ g₂ z y = 0 := fun y => by
    rw [opT, Mt, ccLp_zero h2.1, ccLp_zero h2.2, fld_zero, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, add_zero, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]
  simp only [h3, map_zero, integral_zero]

/-- The averaged operator of the two terms is a continuous function of the position. -/
theorem continuous_avg_opPT (Γ : DensityMatrix d L) (W : Interaction d R) (φ : Mollifier d)
    (η : {η : ℝ // 0 < η}) (f₁ f₂ g₁ g₂ : Cc d) : Continuous fun z : Space d =>
      ∫ y, st Γ (opPT L W f₁ f₂ g₁ g₂ z y (hη L φ η z)) ∂nvol d L :=
  continuous_avg Γ (X := fun z y => opPT L W f₁ f₂ g₁ g₂ z y (hη L φ η z))
    (continuous_opPT W f₁ f₂ g₁ g₂ continuous_fst continuous_snd
      ((continuous_hη φ η).comp continuous_fst))

/-- The two terms as an integral over a fixed ball. -/
theorem pair_add_third (Γ : DensityMatrix d L) (W : Interaction d R) (φ : Mollifier d)
    (η : {η : ℝ // 0 < η}) {f₁ f₂ : Cc d} (g₁ g₂ : Cc d) {r : ℝ}
    (hz : ∀ z : Space d, r ≤ ‖z‖ → f₁.1 z = 0 ∧ (W.mulAt z f₁).1 = 0 ∧ (W.mulAt z f₂).1 = 0) :
    pairTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂ + thirdTerm Γ.avgWord W φ η f₁ f₂ g₁ g₂ =
      ∫ z in Metric.closedBall (0 : Space d) r,
        ∫ y, st Γ (opPT L W f₁ f₂ g₁ g₂ z y (hη L φ η z)) ∂nvol d L := by
  have hcpt := isCompact_closedBall (0 : Space d) r
  have d1 := (continuous_avg Γ
    (continuous_opP (L := L) W φ η f₁ f₂ g₁ g₂)).continuousOn.integrableOn_compact
    (μ := volume) hcpt
  have d2 := (continuous_avg Γ
    (continuous_opT (L := L) W φ η f₁ f₂ g₁ g₂)).continuousOn.integrableOn_compact
    (μ := volume) hcpt
  rw [pairTerm_eq Γ W φ η g₁ g₂ fun z h => (hz z h).1, thirdTerm_eq Γ W φ η g₁ g₂ fun z h =>
    (hz z h).2]
  refine (integral_add d1 d2).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h1 := avg_add Γ
    ((continuous_opP (L := L) W φ η f₁ f₂ g₁ g₂).comp (Continuous.prodMk_right z))
    ((continuous_opT (L := L) W φ η f₁ f₂ g₁ g₂).comp (Continuous.prodMk_right z))
  exact h1

end NYMomentum.E

end
