module

public import NYMomentum.Lib.K.Density

/-!
# The averaged freezing error

(2264-2349): the average over the translations of the freezing error is small relative to the norm,
the number of particles per volume and the kinetic energy per volume, as soon as the mean
oscillation of the multipliers is small.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs R : ℝ}

theorem measurable_ib_prod (r : ℝ) :
    Measurable fun p : Torus d L × Torus d L => ib L r p.1 p.2 :=
  (measurable_ind r).comp (measurable_snd.sub measurable_fst)

theorem measurable_dd_prod (m : Multipliers d L βs) :
    Measurable fun p : Torus d L × Torus d L => dd m p.1 p.2 := by
  unfold dd
  have h1 := (m.meas.2.2.comp measurable_snd).sub (m.meas.2.2.comp measurable_fst)
  have h2 := (m.meas.2.1.comp measurable_snd).sub (m.meas.2.1.comp measurable_fst)
  have h3 := (m.meas.1.comp measurable_snd).sub (m.meas.1.comp measurable_fst)
  exact ((continuous_abs.measurable.comp h1).add h2.norm).add (continuous_abs.measurable.comp h3)

theorem measurable_qy (m : Multipliers d L βs) (r : ℝ) : Measurable (qy m r) := by
  have h : StronglyMeasurable fun p : Torus d L × Torus d L => ib L r p.1 p.2 * dd m p.1 p.2 ^ 2 :=
    ((measurable_ib_prod r).mul ((measurable_dd_prod m).pow_const 2)).stronglyMeasurable
  exact h.integral_prod_right.measurable

theorem measurable_ow_prod (m : Multipliers d L βs) (r : ℝ) :
    Measurable fun p : Torus d L × Torus d L => ow m r p.1 p.2 :=
  (measurable_ib_prod r).mul (((measurable_qy m r).comp measurable_fst).add
    ((measurable_dd_prod m).pow_const 2))

theorem dd_le {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) (y x : Torus d L) :
    dd m y x ≤ 6 * C₀ := by
  have h1 := hm x
  have h2 := hm y
  have h3 : |m.β x - m.β y| ≤ 2 * C₀ := (abs_sub _ _).trans (by linarith [h1.2.2, h2.2.2])
  have h4 : ‖m.ξ x - m.ξ y‖ ≤ 2 * C₀ := (norm_sub_le _ _).trans (by linarith [h1.2.1, h2.2.1])
  have h5 : |m.ζ x - m.ζ y| ≤ 2 * C₀ := (abs_sub _ _).trans (by linarith [h1.1, h2.1])
  rw [dd]
  linarith

theorem dd_sq_le {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) (y x : Torus d L) :
    dd m y x ^ 2 ≤ (6 * C₀) ^ 2 := pow_le_pow_left₀ (dd_nonneg m y x) (dd_le hm y x) 2

theorem qy_le {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) {r v : ℝ} (y : Torus d L)
    (hv : ∫ x, ib L r y x ≤ v) : qy m r y ≤ (6 * C₀) ^ 2 * v := by
  have h : qy m r y ≤ ∫ x, (6 * C₀) ^ 2 * ib L r y x := by
    refine integral_mono (bw_ibdd hm r y).integrable ((bw_ib r y).integrable.const_mul _)
      fun x => ?_
    simp only
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (dd_sq_le hm y x) (ib_nonneg _ _ _)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))

theorem ow_le {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) {r v : ℝ} (y x : Torus d L)
    (hv : ∫ x, ib L r y x ≤ v) : ow m r y x ≤ (6 * C₀) ^ 2 * (v + 1) * ib L r y x := by
  have h1 := qy_le hm y hv
  have h2 := dd_sq_le hm y x
  rw [ow, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (ib_nonneg _ _ _)

/-- Bounded measurable functions are integrable for the normalized volume. -/
theorem integrable_nvol_of_bdd {f : Torus d L → ℝ} (hf : Measurable f) {B : ℝ}
    (h : ∀ y, |f y| ≤ B) : Integrable f (nvol d L) :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ h)

/-- The average of the indicator over the centres. -/
theorem avg_ib_le {r v : ℝ} (hv : ∀ y : Torus d L, ∫ x, ib L r y x ≤ v) (x : Torus d L) :
    ∫ y, ib L r y x ∂nvol d L ≤ (L ^ d)⁻¹ * v := by
  have hL : 0 < L := Fact.out
  rw [integral_nvol, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hv x)) (by positivity)
  exact integral_congr_ae (ae_of_all _ fun y => ind_sub_comm r x y)

/-- The mean square oscillation. -/
def om (m : Multipliers d L βs) (r : ℝ) : ℝ := ∫ y, qy m r y ∂nvol d L

theorem om_nonneg (m : Multipliers d L βs) (r : ℝ) : 0 ≤ om m r :=
  integral_nonneg fun y => qy_nonneg m r y

theorem integrable_qy {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) {r v : ℝ}
    (hv : ∀ y : Torus d L, ∫ x, ib L r y x ≤ v) : Integrable (qy m r) (nvol d L) :=
  integrable_nvol_of_bdd (measurable_qy m r) fun y => by
    rw [abs_of_nonneg (qy_nonneg m r y)]; exact qy_le hm y (hv y)

theorem abs_ow_le {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) {r v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ y : Torus d L, ∫ x, ib L r y x ≤ v) (y x : Torus d L) :
    |ow m r y x| ≤ (6 * C₀) ^ 2 * (v + 1) := by
  rw [abs_of_nonneg (ow_nonneg m r y x)]
  exact (ow_le hm y x (hv y)).trans (mul_le_of_le_one_right (by positivity) (ib_le_one r y x))

theorem abs_ib_le (r : ℝ) (y x : Torus d L) : |ib L r y x| ≤ 1 := by
  rw [abs_of_nonneg (ib_nonneg r y x)]; exact ib_le_one r y x

/-- The averaged oscillation weight. -/
def hw (m : Multipliers d L βs) (r : ℝ) (x : Torus d L) : ℝ := ∫ y, ow m r y x ∂nvol d L

theorem hw_nonneg (m : Multipliers d L βs) (r : ℝ) (x : Torus d L) : 0 ≤ hw m r x :=
  integral_nonneg fun y => ow_nonneg m r y x

theorem hw_le {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) {r v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ y : Torus d L, ∫ x, ib L r y x ≤ v) (x : Torus d L) :
    hw m r x ≤ (6 * C₀) ^ 2 * (v + 1) * ((L ^ d)⁻¹ * v) := by
  have m1 : Measurable fun y : Torus d L => ow m r y x :=
    Measurable.of_uncurry_right (f := fun y x => ow m r y x) (measurable_ow_prod m r)
  have m2 : Measurable fun y : Torus d L => ib L r y x :=
    (measurable_ind r).comp (measurable_const.sub measurable_id)
  have j1 : Integrable (fun y : Torus d L => ow m r y x) (nvol d L) :=
    integrable_nvol_of_bdd m1 fun y => abs_ow_le hm hv0 hv y x
  have j2 : Integrable (fun y : Torus d L => ib L r y x) (nvol d L) :=
    integrable_nvol_of_bdd m2 fun y => abs_ib_le r y x
  have h1 : hw m r x ≤ ∫ y, (6 * C₀) ^ 2 * (v + 1) * ib L r y x ∂nvol d L :=
    integral_mono j1 (j2.const_mul _) fun y => ow_le hm y x (hv y)
  rw [integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (avg_ib_le hv x) (by positivity))

theorem bw_hw {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) {r v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ y : Torus d L, ∫ x, ib L r y x ≤ v) : BW (hw m r) := by
  refine ⟨?_, _, fun x => by rw [abs_of_nonneg (hw_nonneg m r x)]; exact hw_le hm hv0 hv x⟩
  exact ((measurable_ow_prod m r).stronglyMeasurable.integral_prod_left).measurable

/-- The integral of the averaged weight is controlled by the mean oscillation. -/
theorem integral_hw_le {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) {r v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ y : Torus d L, ∫ x, ib L r y x ≤ v) : ∫ x, hw m r x ≤ (v + 1) * om m r := by
  have hi : Integrable (fun p : Torus d L × Torus d L => ow m r p.2 p.1)
      (volume.prod (nvol d L)) :=
    Integrable.of_bound ((measurable_ow_prod m r).comp measurable_swap).aestronglyMeasurable _
      (ae_of_all _ fun p => abs_ow_le hm hv0 hv p.2 p.1)
  have e : ∫ x, hw m r x = ∫ y, (∫ x, ow m r y x) ∂nvol d L := integral_integral_swap hi
  rw [e, om, ← integral_const_mul]
  exact integral_mono hi.integral_prod_right ((integrable_qy hm hv).const_mul _)
    fun y => integral_ow_le hm y (hv y)

/-- The error at `y` is integrable in `y`. -/
theorem integrable_eAt {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) {r v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ y : Torus d L, ∫ x, ib L r y x ≤ v) (δ : ℝ) (ψ : L2 d L (n + 1))
    (D : Fin (n + 1) → Fin d → L2 d L (n + 1)) :
    Integrable (fun y => eAt m r δ y ψ D) (nvol d L) := by
  have i1 := fun φ : L2 d L (n + 1) => integrable_avg_nw (measurable_ib_prod r) (abs_ib_le r) φ
  have i2 := integrable_avg_nw (measurable_ow_prod m r) (abs_ow_le hm hv0 hv) ψ
  exact (((integrable_const δ).add ((integrable_qy hm hv).const_mul δ⁻¹)).mul_const _).add
    ((((i1 ψ).add (integrable_finsetSum _ fun i _ => i1 (D 0 i))).const_mul δ).add
      (i2.const_mul δ⁻¹))

/-- **The averaged freezing error** (2264-2349). -/
theorem avg_eAt_le (hL : 1 ≤ L) {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) {r v : ℝ}
    (hv0 : 0 ≤ v) (hv : ∀ y : Torus d L, ∫ x, ib L r y x ≤ v) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {ψ : sector d L (n + 1)} {D : Fin (n + 1) → Fin d → L2 d L (n + 1)}
    (hD : IsMomentum (ψ : L2 d L (n + 1)) D) :
    ∫ y, eAt m r δ y (ψ : L2 d L (n + 1)) D ∂nvol d L ≤
      (δ + δ⁻¹ * ((1 + 2 * (2 * (1 + M)) ^ d * (v + 1)) * om m r)) * ‖ψ‖ ^ 2 +
      (δ * v + δ⁻¹ * (2 * ((6 * C₀) ^ 2 * (v + 1) * v) * (M ^ 2)⁻¹)) *
        ((L ^ d)⁻¹ * (((n : ℝ) + 1) * ‖ψ‖ ^ 2 + ∑ j, ∑ i, ‖D j i‖ ^ 2)) := by
  have hL0 : 0 < L := Fact.out
  have i1 := fun φ : L2 d L (n + 1) => integrable_avg_nw (measurable_ib_prod r) (abs_ib_le r) φ
  have i2 := integrable_avg_nw (measurable_ow_prod m r) (abs_ow_le hm hv0 hv)
    (ψ : L2 d L (n + 1))
  have i3 := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => i1 (D 0 i)
  have a1 : ∀ φ : L2 d L (n + 1), ∫ y, nw (ib L r y) φ ∂nvol d L ≤
      (L ^ d)⁻¹ * v * (((n : ℝ) + 1) * ‖φ‖ ^ 2) := by
    intro φ
    rw [avg_nw (measurable_ib_prod r) (abs_ib_le r)]
    refine nw_le_const ⟨((measurable_ib_prod r).stronglyMeasurable.integral_prod_left).measurable,
      (L ^ d)⁻¹ * v, fun x => ?_⟩ (avg_ib_le hv) φ
    rw [abs_of_nonneg (integral_nonneg fun y => ib_nonneg r y x)]
    exact avg_ib_le hv x
  have a2 : ∫ y, nw (ow m r y) (ψ : L2 d L (n + 1)) ∂nvol d L ≤
      2 * (2 * (1 + M)) ^ d * ((v + 1) * om m r) * ‖ψ‖ ^ 2 +
      2 * ((6 * C₀) ^ 2 * (v + 1) * ((L ^ d)⁻¹ * v)) * (M ^ 2)⁻¹ * ∑ j, ∑ i, ‖D j i‖ ^ 2 := by
    rw [avg_nw (measurable_ow_prod m r) (abs_ow_le hm hv0 hv)]
    refine (nw_le_density hL (bw_hw hm hv0 hv) (hw_nonneg m r) (hw_le hm hv0 hv) hM hD).trans ?_
    have := integral_hw_le hm hv0 hv
    gcongr
  have a3 : ∑ i, ∫ y, nw (ib L r y) (D 0 i) ∂nvol d L ≤
      (L ^ d)⁻¹ * v * ∑ j, ∑ i, ‖D j i‖ ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => a1 (D 0 i)).trans (le_of_eq ?_)
    rw [← sum_norm_D hD, ← Finset.mul_sum, ← Finset.mul_sum]
  have e : ∫ y, eAt m r δ y (ψ : L2 d L (n + 1)) D ∂nvol d L =
      (δ + δ⁻¹ * om m r) * ‖ψ‖ ^ 2 +
      (δ * ((∫ y, nw (ib L r y) (ψ : L2 d L (n + 1)) ∂nvol d L) +
        ∑ i, ∫ y, nw (ib L r y) (D 0 i) ∂nvol d L) +
      δ⁻¹ * ∫ y, nw (ow m r y) (ψ : L2 d L (n + 1)) ∂nvol d L) := by
    have k1 : Integrable (fun y => (δ + δ⁻¹ * qy m r y) * ‖(ψ : L2 d L (n + 1))‖ ^ 2) (nvol d L) :=
      ((integrable_const δ).add ((integrable_qy hm hv).const_mul δ⁻¹)).mul_const _
    have k2 : Integrable (fun y => δ * (nw (ib L r y) (ψ : L2 d L (n + 1)) +
        ∑ i, nw (ib L r y) (D 0 i))) (nvol d L) := ((i1 _).add i3).const_mul δ
    have k3 : Integrable (fun y => δ⁻¹ * nw (ow m r y) (ψ : L2 d L (n + 1))) (nvol d L) :=
      i2.const_mul δ⁻¹
    simp only [eAt]
    rw [integral_add k1 (by exact k2.add k3), integral_add k2 k3, integral_mul_const,
      integral_add (integrable_const δ) ((integrable_qy hm hv).const_mul δ⁻¹), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add (i1 _) i3,
      integral_finsetSum _ fun i _ => i1 (D 0 i)]
    simp [om]
  rw [e]
  have b1 := mul_le_mul_of_nonneg_left (add_le_add (a1 (ψ : L2 d L (n + 1))) a3) hδ.le
  have b2 := mul_le_mul_of_nonneg_left a2 (inv_nonneg.2 hδ.le)
  have b3 : 0 ≤ δ⁻¹ * (2 * ((6 * C₀) ^ 2 * (v + 1) * v) * (M ^ 2)⁻¹) *
      ((L ^ d)⁻¹ * (((n : ℝ) + 1) * ‖ψ‖ ^ 2)) := by positivity
  have e4 : ‖(ψ : L2 d L (n + 1))‖ = ‖ψ‖ := rfl
  rw [e4] at b1
  set T := ∑ j, ∑ i, ‖D j i‖ ^ 2
  calc _ ≤ (δ + δ⁻¹ * om m r) * ‖ψ‖ ^ 2 +
        (δ * ((L ^ d)⁻¹ * v * (((n : ℝ) + 1) * ‖ψ‖ ^ 2) + (L ^ d)⁻¹ * v * T) +
        δ⁻¹ * (2 * (2 * (1 + M)) ^ d * ((v + 1) * om m r) * ‖ψ‖ ^ 2 +
          2 * ((6 * C₀) ^ 2 * (v + 1) * ((L ^ d)⁻¹ * v)) * (M ^ 2)⁻¹ * T)) := by linarith
    _ ≤ _ := by linarith

end NYMomentum.K

end
