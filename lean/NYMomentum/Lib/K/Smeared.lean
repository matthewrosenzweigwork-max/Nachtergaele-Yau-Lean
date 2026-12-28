module

public import NYMomentum.Lib.A.PropagatorSector
public import NYMomentum.Lib.K.Weight

/-!
# Weighted particle numbers with cut-off point masses

`nS S w Ψ = ∫ w(z) ‖a(δ_z^S) Ψ‖² dz` on Fock space. It behaves well under annihilation and creation
operators, and tends to `nw w ψ` when the cut-off is removed (2320-2349).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The weighted particle number with a cut-off point mass. -/
def nS (S : Finset (Mode d)) (w : Torus d L → ℝ) (Ψ : Fock d L) : ℝ :=
  ∫ z, w z * ‖annihilation (dl S z) Ψ‖ ^ 2

/-- The weighted square integral of a one-particle function with a cut-off. -/
def pS (S : Finset (Mode d)) (w : Torus d L → ℝ) (f : H1 d L) : ℝ :=
  ∫ z, w z * ‖⟪dl S z, f⟫_ℂ‖ ^ 2

/-- Bounded weights times continuous functions are integrable. -/
theorem BW.integrable_mul {b : Torus d L → ℝ} (hb : BW b) {g : Torus d L → ℝ}
    (hg : Continuous g) : Integrable fun z => b z * g z := by
  obtain ⟨C, hC⟩ := hb.2
  exact (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).bdd_mul
    hb.1.aestronglyMeasurable (ae_of_all _ hC)

theorem continuous_ann_dl (S : Finset (Mode d)) (Ψ : Fock d L) :
    Continuous fun z : Torus d L => annihilation (dl S z) Ψ :=
  (continuous_annihilation.comp (continuous_dl S)).clm_apply continuous_const

theorem integrable_nS {w : Torus d L → ℝ} (hw : BW w) (S : Finset (Mode d)) (Ψ : Fock d L) :
    Integrable fun z : Torus d L => w z * ‖annihilation (dl S z) Ψ‖ ^ 2 :=
  hw.integrable_mul (g := fun z => ‖annihilation (dl S z) Ψ‖ ^ 2) ((continuous_ann_dl S Ψ).norm.pow 2)

theorem continuous_inner_dl (S : Finset (Mode d)) (f : H1 d L) :
    Continuous fun z : Torus d L => ⟪dl S z, f⟫_ℂ := (continuous_dl S).inner continuous_const

theorem integrable_pS {w : Torus d L → ℝ} (hw : BW w) (S : Finset (Mode d)) (f : H1 d L) :
    Integrable fun z : Torus d L => w z * ‖⟪dl S z, f⟫_ℂ‖ ^ 2 :=
  hw.integrable_mul (g := fun z => ‖⟪dl S z, f⟫_ℂ‖ ^ 2) ((continuous_inner_dl S f).norm.pow 2)

/-- No particles, no density. -/
theorem nS_single_zero (S : Finset (Mode d)) (w : Torus d L → ℝ) (ψ : sector d L 0) :
    nS S w (lp.single 2 0 ψ : Fock d L) = 0 := by
  simp [nS, annihilation_single_zero]

/-- The norm of a vector of one sector. -/
theorem norm_single (ψ : sector d L n) : ‖(lp.single 2 n ψ : Fock d L)‖ = ‖ψ‖ :=
  (A.sectorIncl d L n).norm_map ψ

/-- The cut-off number is the number of the cut-off function. -/
theorem nS_single_succ {w : Torus d L → ℝ} (hw : BW w) (S : Finset (Mode d))
    (ψ : sector d L (n + 1)) :
    nS S w (lp.single 2 (n + 1) ψ : Fock d L) = nw w (cutP S (ψ : L2 d L (n + 1))) := by
  have h := congrArg Complex.re (integral_dl_pair hw S ψ ψ)
  rw [nw_eq_inner hw, ← Complex.re_ofReal_mul]
  push_cast
  rw [← h, nS, ← RCLike.re_eq_complex_re, ← integral_re]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [annihilation_single_succ, norm_single, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    congr 1
    exact (@inner_self_eq_norm_sq ℂ _ _ _ _ (annS n (dl S z) ψ)).symm
  · have h2 := integrable_nS hw S (lp.single 2 (n + 1) ψ : Fock d L)
    refine (h2.ofReal (𝕜 := ℂ)).congr (ae_of_all _ fun z => ?_)
    simp only
    rw [annihilation_single_succ, norm_single, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl

/-- Removing the cut-off. -/
theorem tendsto_nS {w : Torus d L → ℝ} (hw : BW w) (ψ : sector d L (n + 1)) :
    Tendsto (fun S : Finset (Mode d) => nS S w (lp.single 2 (n + 1) ψ : Fock d L)) atTop
      (𝓝 (nw w (ψ : L2 d L (n + 1)))) := by
  simp_rw [nS_single_succ hw, nw_eq_inner hw]
  have h := tendsto_cutP (ψ : L2 d L (n + 1))
  have h2 := ((C.mulOp (K.at0 w)).continuous.tendsto (ψ : L2 d L (n + 1))).comp h
  exact ((Complex.continuous_re.tendsto _).comp (h.inner h2)).const_mul _

/-- Annihilation operators do not increase the density. -/
theorem nS_ann_le {w : Torus d L → ℝ} (hw : BW w) (h0 : ∀ x, 0 ≤ w x) (S : Finset (Mode d))
    (f : H1 d L) (Ψ : Fock d L) :
    nS S w (annihilation f Ψ) ≤ ‖f‖ ^ 2 * nS S w Ψ := by
  rw [nS, nS, ← integral_const_mul]
  refine integral_mono (integrable_nS hw S _)
    ((integrable_nS hw S _).const_mul _) fun z => ?_
  simp only
  rw [ann_swap, norm_neg]
  have h1 : ‖annihilation f (annihilation (dl S z) Ψ)‖ ≤ ‖f‖ * ‖annihilation (dl S z) Ψ‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact norm_annihilation_le f)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc w z * _ ≤ w z * (‖f‖ * ‖annihilation (dl S z) Ψ‖) ^ 2 := by gcongr; exact h0 z
    _ = _ := by ring

/-- The density after adding a particle. -/
theorem nS_cre_le {w : Torus d L → ℝ} (hw : BW w) (h0 : ∀ x, 0 ≤ w x) (S : Finset (Mode d))
    (f : H1 d L) (Ψ : Fock d L) :
    nS S w ((annihilation f).adjoint Ψ) ≤ 2 * pS S w f * ‖Ψ‖ ^ 2 + 2 * ‖f‖ ^ 2 * nS S w Ψ := by
  have i1 := integrable_pS hw S f
  have i2 := integrable_nS hw S Ψ
  have e : 2 * pS S w f * ‖Ψ‖ ^ 2 + 2 * ‖f‖ ^ 2 * nS S w Ψ =
      ∫ z, (2 * ‖Ψ‖ ^ 2 * (w z * ‖⟪dl S z, f⟫_ℂ‖ ^ 2) +
        2 * ‖f‖ ^ 2 * (w z * ‖annihilation (dl S z) Ψ‖ ^ 2)) := by
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, pS,
      nS]
    ring
  rw [e, nS]
  refine integral_mono (integrable_nS hw S _)
    ((i1.const_mul _).add (i2.const_mul _)) fun z => ?_
  simp only
  rw [ann_cre]
  have h1 : ‖(annihilation f).adjoint (annihilation (dl S z) Ψ)‖ ≤
      ‖f‖ * ‖annihilation (dl S z) Ψ‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
    exact norm_annihilation_le f
  have h2 : ‖⟪dl S z, f⟫_ℂ • Ψ - (annihilation f).adjoint (annihilation (dl S z) Ψ)‖ ≤
      ‖⟪dl S z, f⟫_ℂ‖ * ‖Ψ‖ + ‖f‖ * ‖annihilation (dl S z) Ψ‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    gcongr
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 := mul_le_mul_of_nonneg_left h3 (h0 z)
  refine h4.trans ?_
  have h5 := mul_nonneg (h0 z) (sq_nonneg (‖⟪dl S z, f⟫_ℂ‖ * ‖Ψ‖ - ‖f‖ * ‖annihilation (dl S z) Ψ‖))
  nlinarith

/-- Removing the cut-off in the one-particle integral. -/
theorem tendsto_pS {w : Torus d L → ℝ} (hw : BW w) (f : H1 d L) :
    Tendsto (fun S : Finset (Mode d) => pS S w f) atTop (𝓝 (∫ z, w z * ‖f z‖ ^ 2)) := by
  have e : ∀ g : H1 d L, ∫ z, w z * ‖g z‖ ^ 2 = (⟪g, mulH w g⟫_ℂ).re := by
    intro g
    have hi : Integrable fun x => (w x : ℂ) * (conj (g x) * g x) := by
      refine (L2.integrable_inner (𝕜 := ℂ) g (mulH w g)).congr ?_
      filter_upwards [mulH_ae hw g] with x hx
      rw [hx, RCLike.inner_apply]; ring
    rw [inner_mulH hw, ← RCLike.re_eq_complex_re, ← integral_re hi]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    exact_mod_cast (Complex.ofReal_re _).symm
  have h1 : ∀ S : Finset (Mode d), pS S w f = (⟪proj1 S f, mulH w (proj1 S f)⟫_ℂ).re := by
    intro S
    rw [← e, pS]
    refine integral_congr_ae ?_
    filter_upwards [proj1_ae S f] with z hz
    rw [hz]
  simp_rw [h1]
  rw [e]
  have h2 := tendsto_proj1 f
  exact (Complex.continuous_re.tendsto _).comp
    (h2.inner (((mulH w).continuous.tendsto f).comp h2))

/-- Bound of the weighted third-particle integral. -/
theorem norm_third_le (W : Interaction d R) {b w : Torus d L → ℝ} (hw : BW w) (f : H1 d L)
    (h : ∀ z, |b z| * ‖wz W z f‖ ≤ w z) (S : Finset (Mode d)) (Φ Ψ : Fock d L) :
    ‖∫ z, (b z : ℂ) * ⟪annihilation (dl S z) Φ,
      annihilation (wz W z f) (annihilation (dl S z) Ψ)⟫_ℂ‖ ≤ nS S w Φ + nS S w Ψ := by
  have i1 := integrable_nS hw S Φ
  have i2 := integrable_nS hw S Ψ
  rw [nS, nS, ← integral_add i1 i2]
  refine norm_integral_le_of_norm_le (i1.add i2) (ae_of_all _ fun z => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖⟪annihilation (dl S z) Φ, annihilation (wz W z f) (annihilation (dl S z) Ψ)⟫_ℂ‖ ≤
      ‖annihilation (dl S z) Φ‖ * (‖wz W z f‖ * ‖annihilation (dl S z) Ψ‖) := by
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact norm_annihilation_le _)
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (b z))
  refine h2.trans ?_
  have h3 : 0 ≤ w z := (by positivity : 0 ≤ |b z| * ‖wz W z f‖).trans (h z)
  set p := ‖annihilation (dl S z) Φ‖
  set q := ‖annihilation (dl S z) Ψ‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have h4 := mul_le_mul_of_nonneg_right (h z) (mul_nonneg hp hq)
  have h5 := mul_nonneg h3 (sq_nonneg (p - q))
  have h6 := mul_nonneg h3 (mul_nonneg hp hq)
  nlinarith

end NYMomentum.K

end
