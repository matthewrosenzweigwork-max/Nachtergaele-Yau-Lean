module

public import NYMomentum.Lib.E.Laplace
public import NYMomentum.Lib.E.Compare
public import NYMomentum.Lib.F.Riesz
public import NYMomentum.Lib.J.Periodization
public import NYMomentum.Lib.L.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Localized one-particle functions on a grid (tex 2026-2031)

Translates of one normalized smooth function supported in a cube of side `< ℓ`, centred at the points of a
grid of spacing `ℓ` on the torus. They are orthonormal, have disjoint supports, and their kinetic energy is
bounded independently of `L`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff

@[expose] public noncomputable section

namespace NYMomentum.L

open B E Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The boxing of a function supported in the fundamental cube is isometric. -/
theorem norm_tf_eq (f : Cc d) (hf : Function.support f.1 ⊆ E.cube d L) (y : Torus d L) :
    ‖tf L f y‖ = ‖ccLp f‖ := by
  rw [tf, LinearIsometry.norm_map, resLp]
  change ‖Lp.compMeasurePreservingₗᵢ ℂ rep (measurePreserving_rep (d := d) (L := L))
    (((Lp.memLp (ccLp f)).restrict (E.cube d L)).toLp (ccLp f))‖ = _
  have h0 : AEStronglyMeasurable f.1 (volume : Measure (Space d)) := f.2.1.aestronglyMeasurable
  have h1 := F.coeFn_ccLp f
  rw [LinearIsometry.norm_map, Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_ae h1,
    eLpNorm_congr_ae (ae_restrict_of_ae h1), eLpNorm_restrict_eq_of_support_subset h0 hf]

/-- One normalized bump in a small cube. -/
theorem exists_bump (d : ℕ) {l : ℝ} (hl : 0 < l) :
    ∃ f : CcSmooth d, ‖ccLp f.toCc‖ = 1 ∧ (∀ x, f.1 x ≠ 0 → ‖x‖ < l / 2) ∧
      Function.support f.lap.1 ⊆ {x | ‖x‖ < l / 2} := by
  let φ : ContDiffBump (0 : Space d) := ⟨l / 8, l / 4, by positivity, by linarith⟩
  have hts : tsupport φ ⊆ Metric.closedBall 0 (l / 4) := φ.tsupport_eq.subset
  let f₀ : CcSmooth d := F.ofRealCc φ φ.contDiff φ.hasCompactSupport
  have hne : ccLp f₀.toCc ≠ 0 := by
    intro h
    have h1 : f₀.1 =ᵐ[volume] (0 : Space d → ℂ) :=
      (F.coeFn_ccLp f₀.toCc).symm.trans (h ▸ Lp.coeFn_zero ℂ 2 volume)
    have h2 : f₀.1 = 0 := (Continuous.ae_eq_iff_eq volume f₀.toCc.2.1 continuous_zero).1 h1
    have h3 : f₀.1 0 = 1 := by
      change ((φ 0 : ℝ) : ℂ) = 1
      rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le), Complex.ofReal_one]
    rw [h2] at h3
    exact zero_ne_one h3
  set c : ℝ := ‖ccLp f₀.toCc‖⁻¹ with hc
  let f : CcSmooth d := F.ofRealCc (fun x => c * φ x) (contDiff_const.mul φ.contDiff)
    φ.hasCompactSupport.mul_left
  have hf (x : Space d) (hx : ‖x‖ ≥ l / 4 + l / 8) : f.1 =ᶠ[𝓝 x] fun _ => 0 := by
    have ho : IsOpen {y : Space d | l / 4 < ‖y‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [ho.mem_nhds (show l / 4 < ‖x‖ by linarith)] with y hy
    change ((c * φ y : ℝ) : ℂ) = 0
    rw [φ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hy), mul_zero, Complex.ofReal_zero]
  refine ⟨f, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : ccLp f.toCc = (c : ℂ) • ccLp f₀.toCc := by
      refine Lp.ext ?_
      filter_upwards [F.coeFn_ccLp f.toCc, F.coeFn_ccLp f₀.toCc,
        Lp.coeFn_smul (c : ℂ) (ccLp f₀.toCc)] with x h1 h2 h3
      rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul]
      exact Complex.ofReal_mul c (φ x)
    rw [h1, norm_smul, Complex.norm_real, hc, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  · by_contra h
    exact hx (hf x (by linarith)).self_of_nhds
  · by_contra h
    refine hx ?_
    change Laplacian.laplacian f.1 x = 0
    have h1 : l / 2 ≤ ‖x‖ := not_lt.1 h
    rw [(InnerProductSpace.laplacian_congr_nhds (hf x (by linarith))).eq_of_nhds]
    simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]

/-- Distinct grid points on a circle have distance at least the spacing. -/
theorem le_norm_grid {l : ℝ} (hl : 0 < l) {M : ℕ} (hM : l * M ≤ L) {a b : Fin M} (hab : a ≠ b) :
    l ≤ ‖((l * a : ℝ) : AddCircle L) - ((l * b : ℝ) : AddCircle L)‖ := by
  have hL : 0 < L := Fact.out
  rw [← AddCircle.coe_sub, AddCircle.norm_eq]
  set r : ℤ := round (L⁻¹ * (l * a - l * b))
  have h1 : l ≤ |l * a - l * b| := by
    rw [← mul_sub, abs_mul, abs_of_pos hl]
    refine le_mul_of_one_le_right hl.le ?_
    have h : ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast fun h => hab (Fin.ext h)
    exact_mod_cast Int.one_le_abs h
  have h2 : |l * a - l * b| ≤ L - l := by
    have ha : (a : ℝ) + 1 ≤ M := by exact_mod_cast a.2
    have hb : (b : ℝ) + 1 ≤ M := by exact_mod_cast b.2
    have ha0 : (0 : ℝ) ≤ a := by positivity
    have hb0 : (0 : ℝ) ≤ b := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  by_cases hr : r = 0
  · rw [hr]; simpa using h1
  · have h3 : L ≤ |(r : ℝ) * L| := by
      rw [abs_mul, abs_of_pos hL]
      exact le_mul_of_one_le_left hL.le (by exact_mod_cast Int.one_le_abs hr)
    have h4 := abs_sub_abs_le_abs_sub ((r : ℝ) * L) (l * a - l * b)
    rw [abs_sub_comm ((r : ℝ) * L)] at h4
    linarith

/-- The grid. -/
def grid (L l : ℝ) (M : ℕ) (a : Fin d → Fin M) : Torus d L := fun i => ((l * a i : ℝ) : AddCircle L)

theorem grid_disjoint {l : ℝ} (hl : 0 < l) {M : ℕ} (hM : l * M ≤ L) :
    Pairwise (Function.onFun Disjoint fun a : Fin d → Fin M => Metric.ball (grid L l M a) (l / 2)) := by
  intro a b hab
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
  refine Metric.ball_disjoint_ball ?_
  rw [add_halves]
  refine (le_norm_grid hl hM hi).trans ?_
  rw [← dist_eq_norm]
  exact dist_le_pi_dist (grid L l M a) (grid L l M b) i

/-- The norm on the circle is at most the size of the representative. -/
theorem norm_apply_le_rep (x : Torus d L) (i : Fin d) : ‖x i‖ ≤ ‖rep x‖ := by
  have h : ((rep x).ofLp i : AddCircle L) = x i := (AddCircle.equivIco L (-(L / 2))).symm_apply_apply (x i)
  refine le_trans ?_ (PiLp.norm_apply_le (rep x) i)
  have hL : 0 < L := Fact.out
  rw [← h, (AddCircle.norm_coe_eq_abs_iff L hL.ne').2, Real.norm_eq_abs]
  rw [abs_of_pos hL]
  exact J.abs_rep_apply_le x i

/-- (tex 2026-2031) The packets. -/
theorem exists_packets (d : ℕ) {l : ℝ} (hl : 0 < l) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (L : ℝ) [Fact (0 < L)] (M : ℕ), l ≤ L → l * M ≤ L →
      ∃ g : (Fin d → Fin M) → H1 d L, Orthonormal ℂ g ∧
        (∀ a, ∀ᵐ x, g a x ≠ 0 → x ∈ Metric.ball (grid L l M a) (l / 2)) ∧
        ∀ a, ∑' k : Mode d, ENNReal.ofReal (‖momentum L k‖ ^ 2) *
          ENNReal.ofReal (‖⟪pw L k, g a⟫_ℂ‖ ^ 2) ≤ ENNReal.ofReal T := by
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_bump d hl
  refine ⟨(1 + ‖ccLp f.lap‖ ^ 2) / 2, by positivity, fun L _ M hL hM => ?_⟩
  have hcube : {x : Space d | ‖x‖ < l / 2} ⊆ E.cube d L := fun x hx i => by
    have h := (PiLp.norm_apply_le x i).trans_lt hx
    rw [Real.norm_eq_abs, abs_lt] at h
    exact ⟨by linarith, by linarith⟩
  have hs1 : Function.support f.toCc.1 ⊆ E.cube d L := fun x hx => hcube (hf2 x hx)
  have hs2 : Function.support f.lap.1 ⊆ E.cube d L := hf3.trans hcube
  have hsupp (a : Fin d → Fin M) :
      ∀ᵐ x, tf L f.toCc (grid L l M a) x ≠ 0 → x ∈ Metric.ball (grid L l M a) (l / 2) := by
    have h1 := (E.toLp_box (L := L) f.toCc (grid L l M a)) ▸ MemLp.coeFn_toLp (f.toCc.memLp_box L (grid L l M a))
    filter_upwards [h1] with x hx h
    rw [tf, hx] at h
    have h2 := hf2 _ h
    rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hl)]
    intro i
    rw [dist_eq_norm]
    exact (norm_apply_le_rep (x - grid L l M a) i).trans_lt h2
  refine ⟨fun a => tf L f.toCc (grid L l M a), ⟨fun a => ?_, fun a b hab => ?_⟩, hsupp, fun a => ?_⟩
  · rw [norm_tf_eq _ hs1, hf1]
  · change ⟪tf L f.toCc (grid L l M a), tf L f.toCc (grid L l M b)⟫_ℂ = 0
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hsupp a, hsupp b] with x h1 h2
    by_cases h3 : tf L f.toCc (grid L l M a) x = 0
    · rw [h3]; simp
    · have h4 : tf L f.toCc (grid L l M b) x = 0 := by
        by_contra h4
        exact Set.disjoint_left.1 (grid_disjoint hl hM hab) (h1 h3) (h2 h4)
      rw [h4]; simp
  · set y := grid L l M a
    have hk := isKin_tf f hs1 hs2 y
    have b1 := orthonormal_pw (d := d) (L := L) |>.tsum_inner_products_le (x := tf L f.toCc y)
    have b2 := orthonormal_pw (d := d) (L := L) |>.tsum_inner_products_le (x := tf L f.lap y)
    have s1 := orthonormal_pw (d := d) (L := L) |>.inner_products_summable (x := tf L f.toCc y)
    have s2 := orthonormal_pw (d := d) (L := L) |>.inner_products_summable (x := tf L f.lap y)
    rw [norm_tf_eq _ hs1, hf1, one_pow] at b1
    rw [norm_tf_eq _ hs2] at b2
    have h (k : Mode d) : ‖momentum L k‖ ^ 2 * ‖⟪pw L k, tf L f.toCc y⟫_ℂ‖ ^ 2 ≤
        (‖⟪pw L k, tf L f.toCc y⟫_ℂ‖ ^ 2 + ‖⟪pw L k, tf L f.lap y⟫_ℂ‖ ^ 2) / 2 := by
      have h1 := congrArg norm (hk k)
      rw [inner_smul_right, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (by positivity)] at h1
      norm_num at h1
      have h2 : ‖momentum L k‖ ^ 2 * ‖⟪pw L k, tf L f.toCc y⟫_ℂ‖ = ‖⟪pw L k, tf L f.lap y⟫_ℂ‖ := by
        linarith
      rw [sq ‖⟪pw L k, tf L f.toCc y⟫_ℂ‖, ← mul_assoc, h2]
      nlinarith [sq_nonneg (‖⟪pw L k, tf L f.toCc y⟫_ℂ‖ - ‖⟪pw L k, tf L f.lap y⟫_ℂ‖)]
    simp only [← ENNReal.ofReal_mul (sq_nonneg ‖momentum L _‖)]
    refine (_root_.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (h k)).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((s1.add s2).div_const 2),
      tsum_div_const, s1.tsum_add s2]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end NYMomentum.L

end
