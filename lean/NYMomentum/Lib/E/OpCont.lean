module

public import NYMomentum.Defs.PairTerm
public import NYMomentum.Defs.ThirdTerm
public import NYMomentum.Lib.E.OpTerms

/-!
# Continuity in the positions, and the terms of the weak equation

The operators of the pair term and of the third-particle term depend continuously, in norm, on the
position and the translation. The terms `pairTerm` and `thirdTerm` of an averaged word functional
are integrals of the expectations of these operators.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- Translations on the torus are jointly continuous. -/
theorem continuous_trn₂ : Continuous fun p : Torus d L × H1 d L => trn p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun q : Torus d L × H1 d L => ‖q.2 - p.2‖ + ‖trn q.1 p.2 - trn p.1 p.2‖)
      (𝓝 p) (𝓝 0) := by
    have h2 : Continuous fun q : Torus d L × H1 d L =>
        ‖q.2 - p.2‖ + ‖trn q.1 p.2 - trn p.1 p.2‖ :=
      (continuous_snd.sub continuous_const).norm.add
        (((continuous_trn p.2).comp continuous_fst).sub continuous_const).norm
    have h3 := h2.tendsto p
    simpa using h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) h1
  have h4 : trn q.1 q.2 - trn p.1 p.2 = trn q.1 (q.2 - p.2) + (trn q.1 p.2 - trn p.1 p.2) := by
    rw [map_sub]; abel
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometry.norm_map]

/-- Continuity of the translated field in both arguments. -/
theorem Continuous.ah {X : Type*} [TopologicalSpace X] {y : X → Torus d L} {h : X → H1 d L}
    (hy : Continuous y) (hh : Continuous h) : Continuous fun x => E.ah (y x) (h x) :=
  (annL d L).continuous.comp (continuous_trn₂.comp (hy.prodMk hh))

/-- Continuity of the smeared field in both arguments. -/
theorem Continuous.fld {X : Type*} [TopologicalSpace X] {y : X → Torus d L} {f : X → OneP d}
    (hy : Continuous y) (hf : Continuous f) : Continuous fun x => E.fld L (y x) (f x) :=
  Continuous.ah hy ((resLp d L).continuous.comp hf)

/-- The adjoint of a continuous family is continuous. -/
theorem Continuous.adj {X : Type*} [TopologicalSpace X] {A : X → Op d L} (hA : Continuous A) :
    Continuous fun x => (A x).adjoint :=
  (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Fock d L) (F := Fock d L)).continuous.comp hA

/-- The mollifier depends continuously on its centre, in `L²`. -/
theorem continuous_ccLp_at (φ : Mollifier d) (η : {η : ℝ // 0 < η}) :
    Continuous fun z : Space d => ccLp (φ.at η z) := by
  have e : ∀ z : Space d, ccLp (φ.at η z) = Lp.compMeasurePreserving (fun x => x - z)
      (measurePreserving_sub_right volume z) (ccLp (φ.at η 0)) := by
    intro z
    refine Lp.ext ?_
    filter_upwards [ccLp_ae (φ.at η z), Lp.coeFn_compMeasurePreserving (ccLp (φ.at η 0))
      (measurePreserving_sub_right (volume : Measure (Space d)) z),
      (measurePreserving_sub_right (volume : Measure (Space d)) z).quasiMeasurePreserving.ae
        (ccLp_ae (φ.at η 0))] with x h1 h2 h3
    rw [h1, h2, Function.comp_apply, h3]
    change _ = (((η.1 ^ d)⁻¹ * φ.toFun (η.1⁻¹ • (x - z - 0)) : ℝ) : ℂ)
    rw [sub_zero]
    rfl
  rw [show (fun z : Space d => ccLp (φ.at η z)) = _ from funext e]
  have hg : Continuous fun z : Space d => (⟨fun x => x - z, by fun_prop⟩ : C(Space d, Space d)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous fun p : Space d × Space d => p.2 - p.1
      fun_prop)
  exact Continuous.compMeasurePreservingLp (continuous_const (y := ccLp (φ.at η 0))) hg
    (fun z => measurePreserving_sub_right volume z) (by norm_num)

/-- Multiplication by the translated interaction depends continuously on the translation. -/
theorem continuous_ccLp_mulAt (W : Interaction d R) (f : Cc d) :
    Continuous fun z : Space d => ccLp (W.mulAt z f) := by
  have hu : UniformContinuous W.toFun :=
    (A.hasCompactSupport_interaction W).uniformContinuous_of_continuous W.continuous'
  refine Metric.continuous_iff.2 fun z ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu (ε / (‖ccLp f‖ + 1)) (by positivity)
  refine ⟨δ, hδ, fun z' hz' => ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖ccLp (W.mulAt z' f) - ccLp (W.mulAt z f)‖ ≤ ε / (‖ccLp f‖ + 1) * ‖ccLp f‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [ccLp_ae (W.mulAt z' f), ccLp_ae (W.mulAt z f), ccLp_ae f,
      Lp.coeFn_sub (ccLp (W.mulAt z' f)) (ccLp (W.mulAt z f))] with x h1 h2 h3 h4
    rw [h4, Pi.sub_apply, h1, h2, h3]
    change ‖(W.toFun (x - z') : ℂ) * f.1 x - (W.toFun (x - z) : ℂ) * f.1 x‖ ≤ _
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h5 := h (a := x - z') (b := x - z) (by
      rw [dist_eq_norm] at hz' ⊢
      rwa [sub_sub_sub_cancel_left, ← norm_neg, neg_sub])
    rw [dist_eq_norm] at h5
    exact h5.le
  refine h1.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg (ccLp f)]

/-- The operator of the two terms depends continuously on positions and translations. -/
theorem continuous_opPT (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) {X : Type*}
    [TopologicalSpace X] {z : X → Space d} {y : X → Torus d L} {h : X → H1 d L}
    (hz : Continuous z) (hy : Continuous y) (hh : Continuous h) :
    Continuous fun x => opPT L W f₁ f₂ g₁ g₂ (z x) (y x) (h x) := by
  have hG : Continuous fun x => GG L g₁ g₂ (y x) :=
    (Continuous.fld hy continuous_const).clm_comp (Continuous.fld hy continuous_const)
  have hA : Continuous fun x => ah (y x) (h x) := Continuous.ah hy hh
  have hW : ∀ f : Cc d, Continuous fun x => fld L (y x) (ccLp (W.mulAt (z x) f)) := fun f =>
    Continuous.fld hy ((continuous_ccLp_mulAt W f).comp hz)
  have hF : ∀ f : Cc d, Continuous fun x => fld L (y x) (ccLp f) := fun f =>
    Continuous.fld hy continuous_const
  have hM : Continuous fun x => Mp L W f₁ f₂ (z x) (y x) :=
    (Complex.continuous_conj.comp (f₁.2.1.comp hz)).smul (hW f₂)
  have hN : Continuous fun x => Mt L W f₁ f₂ (z x) (y x) :=
    ((hF f₂).clm_comp (hW f₁)).add ((hW f₂).clm_comp (hF f₁))
  exact ((Continuous.adj hG).clm_comp (hM.clm_comp hA)).add
    ((Continuous.adj (hG.clm_comp hA)).clm_comp (hN.clm_comp hA))

/-- A radius beyond which the two terms vanish. -/
theorem exists_radius (W : Interaction d R) (f₁ f₂ : Cc d) : ∃ r : ℝ, 0 < r ∧ |R| < r ∧
    (∀ x, r - |R| ≤ ‖x‖ → f₁.1 x = 0 ∧ f₂.1 x = 0) ∧
    ∀ z : Space d, r ≤ ‖z‖ → f₁.1 z = 0 ∧ (W.mulAt z f₁).1 = 0 ∧ (W.mulAt z f₂).1 = 0 := by
  obtain ⟨r₁, h1⟩ := f₁.2.2.isCompact.isBounded.subset_closedBall (0 : Space d)
  obtain ⟨r₂, h2⟩ := f₂.2.2.isCompact.isBounded.subset_closedBall (0 : Space d)
  set s := |r₁| + |r₂| + 1
  have hs : ∀ x, s ≤ ‖x‖ → f₁.1 x = 0 ∧ f₂.1 x = 0 := by
    intro x hx
    constructor
    · by_contra h
      have h3 := h1 (subset_tsupport _ h)
      rw [mem_closedBall_zero_iff] at h3
      linarith [le_abs_self r₁, abs_nonneg r₂]
    · by_contra h
      have h3 := h2 (subset_tsupport _ h)
      rw [mem_closedBall_zero_iff] at h3
      linarith [le_abs_self r₂, abs_nonneg r₁]
  have hs0 : 0 < s := by positivity
  have hW : ∀ (f : Cc d), (∀ x, s ≤ ‖x‖ → f.1 x = 0) → ∀ z : Space d, s + |R| < ‖z‖ →
      (W.mulAt z f).1 = 0 := by
    intro f hf z hz
    funext x
    change (W.toFun (x - z) : ℂ) * f.1 x = 0
    by_cases hx : s ≤ ‖x‖
    · rw [hf x hx, mul_zero]
    · have h3 : W.toFun (x - z) = 0 := by
        by_contra h
        have h4 := W.support' (subset_tsupport _ h)
        rw [mem_closedBall_zero_iff] at h4
        have h5 : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
          have := norm_sub_le x (x - z)
          rwa [sub_sub_cancel] at this
        linarith [le_abs_self R]
      rw [h3]; simp
  refine ⟨s + |R| + 1, by positivity, by linarith, fun x hx => hs x (by linarith),
    fun z hz => ⟨(hs z (by linarith [abs_nonneg R])).1, hW f₁ (fun x hx => (hs x hx).1) z
      (by linarith), hW f₂ (fun x hx => (hs x hx).2) z (by linarith)⟩⟩

/-- The class of the zero function. -/
theorem ccLp_zero {f : Cc d} (h : f.1 = 0) : ccLp f = 0 := by
  refine Lp.ext ?_
  filter_upwards [ccLp_ae f, Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))] with x h1 h2
  rw [h1, h2, h]

/-- The field with argument zero. -/
theorem fld_zero (y : Torus d L) : fld L y (0 : OneP d) = 0 := by
  have := fld_smul (L := L) y 0 (0 : OneP d)
  simpa using this

/-- Far away the two terms vanish. -/
theorem opPT_eq_zero (W : Interaction d R) {f₁ f₂ : Cc d} (g₁ g₂ : Cc d) {z : Space d}
    (hz : f₁.1 z = 0 ∧ (W.mulAt z f₁).1 = 0 ∧ (W.mulAt z f₂).1 = 0) (y : Torus d L)
    (h : H1 d L) : opPT L W f₁ f₂ g₁ g₂ z y h = 0 := by
  rw [opPT, Mp, Mt, hz.1, ccLp_zero hz.2.1, ccLp_zero hz.2.2, fld_zero, map_zero, zero_smul,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp,
    add_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.comp_zero, add_zero]

end NYMomentum.E

end
