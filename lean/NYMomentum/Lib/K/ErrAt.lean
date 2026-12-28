module

public import NYMomentum.Lib.K.ErrBound

/-!
# The bound of the freezing error at one translation

(2264-2349): all constants are independent of the box, of the number of particles, of the
translation and of the multipliers.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs R : ℝ}

/-- Bounds of a test function and its derivatives: norm, supremum, radius of the support. -/
def TestB (f : CcSmooth d) (A F ρ : ℝ) : Prop :=
  ‖ccLp f.toCc‖ ≤ A ∧ (∀ x, ‖f.toCc.1 x‖ ≤ F ∧ ∀ i, ‖(dCc f i).1 x‖ ≤ F) ∧
    ∀ x, ρ < ‖x‖ → f.toCc.1 x = 0 ∧ ∀ i, (dCc f i).1 x = 0

/-- The weight which measures the oscillation near `y`. -/
def ow (m : Multipliers d L βs) (r : ℝ) (y x : Torus d L) : ℝ :=
  ib L r y x * (qy m r y + dd m y x ^ 2)

omit [Fact (0 < L)] in
theorem BW.const (c : ℝ) : BW fun _ : Torus d L => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem bw_ow {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) (r : ℝ) (y : Torus d L) :
    BW (ow m r y) := (bw_ib r y).mul ((BW.const _).add (bw_sq (bw_dd hm y)))

theorem ow_nonneg (m : Multipliers d L βs) (r : ℝ) (y x : Torus d L) : 0 ≤ ow m r y x :=
  mul_nonneg (ib_nonneg _ _ _) (add_nonneg (qy_nonneg _ _ _) (sq_nonneg _))

/-- The integral of the oscillation weight. -/
theorem integral_ow_le {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) {r v : ℝ} (y : Torus d L)
    (hv : ∫ x, ib L r y x ≤ v) : ∫ x, ow m r y x ≤ (v + 1) * qy m r y := by
  have e : ∀ x, ow m r y x = qy m r y * ib L r y x + ib L r y x * dd m y x ^ 2 := fun x => by
    rw [ow]; ring
  rw [integral_congr_ae (ae_of_all _ e),
    integral_add ((bw_ib r y).integrable.const_mul _) (bw_ibdd hm r y).integrable,
    integral_const_mul]
  have h := mul_le_mul_of_nonneg_left hv (qy_nonneg m r y)
  have h2 : ∫ x, ib L r y x * dd m y x ^ 2 = qy m r y := rfl
  rw [h2]
  linarith

/-- Young's inequality for a square root. -/
theorem sqrt_mul_le {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (t : ℝ) : √q * t ≤ δ * t ^ 2 + δ⁻¹ * q := by
  have h1 : 0 ≤ δ⁻¹ * (√q - δ * t) ^ 2 := by positivity
  have h2 : δ⁻¹ * (√q - δ * t) ^ 2 = δ⁻¹ * √q ^ 2 + δ * t ^ 2 - 2 * (√q * t) := by
    field_simp
    ring
  rw [Real.sq_sqrt hq] at h2
  have h3 : 0 ≤ δ * t ^ 2 + δ⁻¹ * q := by positivity
  linarith

/-- **The two-body part of the freezing error at `y`.** -/
theorem norm_vF_at_le (W : Interaction d R) (hR : 0 ≤ R) (hL : 2 * R < L) {M : ℝ}
    (hM : ∀ x, |W.toFun x| ≤ M) {A F ρ v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ y : Torus d L, ∫ x, ib L (ρ + R) y x ≤ v) {m : Multipliers d L βs} {C₀ : ℝ}
    (hm : PB m C₀) {f₁ f₂ g₁ g₂ : CcSmooth d} (h1 : TestB f₁ A F ρ) (h2 : TestB f₂ A F ρ)
    (h3 : TestB g₁ A F ρ) (h4 : TestB g₂ A F ρ) (y : Torus d L) (ψ : sector d L (n + 2)) {δ : ℝ}
    (hδ : 0 < δ) :
    ‖vF (fun _ => C.mulOp (uW W fun x => m.β x - m.β y)) (tf L f₁.toCc y) (tf L f₂.toCc y)
      (A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ) ψ‖ ≤
      M * F * (v + 1) * (2 * A ^ 4 * F ^ 2 * (v + 1) + (2 * A ^ 6 + A ^ 4 + A ^ 2 + 1)) *
        ((δ + δ⁻¹ * qy m (ρ + R) y) * ‖ψ‖ ^ 2 +
          (δ * nw (ib L (ρ + R) y) (ψ : L2 d L (n + 2)) +
            δ⁻¹ * nw (ow m (ρ + R) y) (ψ : L2 d L (n + 2)))) := by
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (h1.2.1 0).1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans h1.1
  set r := ρ + R with hr
  set Q := qy m r y with hQ
  have hQ0 : 0 ≤ Q := qy_nonneg _ _ _
  set K₁ := M * F * (v + 1) with hK₁
  have hK0 : 0 ≤ K₁ := by positivity
  set w : Torus d L → ℝ := fun z => K₁ * (δ * ib L r y z + δ⁻¹ * ow m r y z) with hw
  have hwB : BW w := (((bw_ib r y).const_mul δ).add ((bw_ow hm r y).const_mul δ⁻¹)).const_mul K₁
  have hw0 : ∀ z, 0 ≤ w z := fun z => mul_nonneg hK0 (add_nonneg
    (mul_nonneg hδ.le (ib_nonneg _ _ _)) (mul_nonneg (inv_nonneg.2 hδ.le) (ow_nonneg _ _ _ _)))
  have hb : BW fun x => m.β x - m.β y := hm.bwβ.sub_const _
  have bβ : ∀ x, |m.β x - m.β y| ≤ dd m y x := fun x => by
    unfold dd; linarith [norm_nonneg (m.ξ x - m.ξ y), abs_nonneg (m.ζ x - m.ζ y)]
  have hvr : ∀ y' : Torus d L, ∫ x, ib L ρ y' x ≤ v := fun y' =>
    (integral_mono (bw_ib ρ y').integrable (bw_ib r y').integrable
      (ib_mono (by linarith) y')).trans (hv y')
  -- the weight without operator
  have k1 : ∀ {g : CcSmooth d}, TestB g A F ρ → ∀ z,
      ‖wz W z (mulH (fun x => m.β x - m.β y) (tf L g.toCc y))‖ ≤ w z := by
    intro g hg z
    refine (norm_wz_mulH_le W hL hM (fun x => (hg.2.1 x).1) (fun x hx => (hg.2.2 x hx).1) hb y
      z).trans ?_
    have q1 : ∫ x, ib L ρ y x * (m.β x - m.β y) ^ 2 ≤ Q := by
      refine le_trans ?_ (qy_mono hm (by linarith : ρ ≤ r) y)
      refine integral_mono ((bw_ib ρ y).mul (bw_sq hb)).integrable (bw_ibdd hm ρ y).integrable
        fun x => mul_le_mul_of_nonneg_left ?_ (ib_nonneg _ _ _)
      rw [← sq_abs (m.β x - m.β y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (bβ x) 2
    have q2 : √(∫ x, ib L ρ y x * (m.β x - m.β y) ^ 2) ≤ δ + δ⁻¹ * Q := by
      refine (Real.sqrt_le_sqrt q1).trans ?_
      have := sqrt_mul_le hQ0 hδ 1
      simpa using this
    have hI := ib_nonneg (L := L) r y z
    have hd2 : 0 ≤ δ⁻¹ * (ib L r y z * dd m y z ^ 2) :=
      mul_nonneg (inv_nonneg.2 hδ.le) (mul_nonneg hI (sq_nonneg _))
    calc M * F * ib L r y z * √(∫ x, ib L ρ y x * (m.β x - m.β y) ^ 2)
        ≤ M * F * ib L r y z * (δ + δ⁻¹ * Q) := by gcongr
      _ ≤ M * F * ib L r y z * (δ + δ⁻¹ * Q) +
          (M * F * v * (ib L r y z * (δ + δ⁻¹ * Q)) +
            K₁ * (δ⁻¹ * (ib L r y z * dd m y z ^ 2))) := by
          have : 0 ≤ M * F * v * (ib L r y z * (δ + δ⁻¹ * Q)) := by positivity
          have := mul_nonneg hK0 hd2
          linarith
      _ = w z := by simp only [hw, hK₁, ow]; ring
  have k2 : ∀ {g : CcSmooth d}, TestB g A F ρ → ∀ z,
      |m.β z - m.β y| * ‖wz W z (tf L g.toCc y)‖ ≤ w z := by
    intro g hg z
    have p1 := norm_wz_tf_le W hL hM (fun x => (hg.2.1 x).1) (fun x hx => (hg.2.2 x hx).1) hvr y z
    have hI := ib_nonneg (L := L) r y z
    have hD0 := dd_nonneg m y z
    have p2 : dd m y z * √v ≤ (v + 1) * (δ + δ⁻¹ * dd m y z ^ 2) := by
      have s1 := sqrt_mul_le (sq_nonneg (dd m y z)) hδ (√v)
      rw [Real.sqrt_sq hD0, Real.sq_sqrt hv0] at s1
      have s2 : 0 ≤ v * (δ⁻¹ * dd m y z ^ 2) := by positivity
      linarith
    calc |m.β z - m.β y| * ‖wz W z (tf L g.toCc y)‖
        ≤ dd m y z * (M * F * ib L r y z * √v) :=
          mul_le_mul (bβ z) p1 (norm_nonneg _) hD0
      _ = M * F * ib L r y z * (dd m y z * √v) := by ring
      _ ≤ M * F * ib L r y z * ((v + 1) * (δ + δ⁻¹ * dd m y z ^ 2)) := by gcongr
      _ ≤ M * F * ib L r y z * ((v + 1) * (δ + δ⁻¹ * dd m y z ^ 2)) +
          K₁ * (δ⁻¹ * (ib L r y z * Q)) := by
          have : 0 ≤ K₁ * (δ⁻¹ * (ib L r y z * Q)) := by positivity
          linarith
      _ = w z := by simp only [hw, hK₁, ow]; ring
  have key := norm_vF_le W hb hwB hw0 ((norm_tf_le f₁.toCc y).trans h1.1)
    ((norm_tf_le f₂.toCc y).trans h2.1) ((norm_tf_le g₁.toCc y).trans h3.1)
    ((norm_tf_le g₂.toCc y).trans h4.1) (k1 h1) (k2 h1) (k1 h2) (k2 h2) ψ
  refine key.trans ?_
  -- the integral of the weight against the test function
  have hwi : ∫ z, w z * ‖tf L f₂.toCc y z‖ ^ 2 ≤ F ^ 2 * (K₁ * ((v + 1) * (δ + δ⁻¹ * Q))) := by
    have i1 : ∫ z, w z * ‖tf L f₂.toCc y z‖ ^ 2 ≤ ∫ z, F ^ 2 * w z := by
      refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (hw0 z) (sq_nonneg _))
        (hwB.integrable.const_mul _) ?_
      filter_upwards [tf_ae (L := L) f₂.toCc y] with z hz
      rw [hz, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (h2.2.1 _).1 2) (hw0 z)
    refine i1.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simp only [hw]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [integral_add ((bw_ib r y).integrable.const_mul _) ((bw_ow hm r y).integrable.const_mul _),
      integral_const_mul, integral_const_mul]
    have j1 := mul_le_mul_of_nonneg_left (hv y) hδ.le
    have j2 := mul_le_mul_of_nonneg_left (integral_ow_le hm y (hv y)) (inv_nonneg.2 hδ.le)
    have j3 : δ⁻¹ * ((v + 1) * Q) = (v + 1) * (δ⁻¹ * Q) := by ring
    rw [j3] at j2
    linarith
  have hnw : nw w (ψ : L2 d L (n + 2)) = K₁ * (δ * nw (ib L r y) (ψ : L2 d L (n + 2)) +
      δ⁻¹ * nw (ow m r y) (ψ : L2 d L (n + 2))) := by
    simp only [hw]
    rw [nw_const_mul, nw_add ((bw_ib r y).const_mul δ) ((bw_ow hm r y).const_mul δ⁻¹),
      nw_const_mul, nw_const_mul]
  have hN1 : 0 ≤ nw (ib L r y) (ψ : L2 d L (n + 2)) := nw_nonneg (ib_nonneg r y) _
  have hN2 : 0 ≤ nw (ow m r y) (ψ : L2 d L (n + 2)) := nw_nonneg (ow_nonneg m r y) _
  rw [hnw]
  set N := δ * nw (ib L r y) (ψ : L2 d L (n + 2)) + δ⁻¹ * nw (ow m r y) (ψ : L2 d L (n + 2))
  have hN : 0 ≤ N := by positivity
  set P := (δ + δ⁻¹ * Q) * ‖ψ‖ ^ 2 with hP
  have hP0 : 0 ≤ P := by positivity
  set A' := 2 * A ^ 6 + A ^ 4 + A ^ 2 + 1
  have hA' : 0 ≤ A' := by positivity
  calc 2 * A ^ 4 * (∫ z, w z * ‖tf L f₂.toCc y z‖ ^ 2) * ‖ψ‖ ^ 2 + A' * (K₁ * N)
      ≤ 2 * A ^ 4 * (F ^ 2 * (K₁ * ((v + 1) * (δ + δ⁻¹ * Q)))) * ‖ψ‖ ^ 2 + A' * (K₁ * N) := by
        gcongr
    _ = K₁ * (2 * A ^ 4 * F ^ 2 * (v + 1)) * P + K₁ * A' * N := by rw [hP]; ring
    _ ≤ K₁ * (2 * A ^ 4 * F ^ 2 * (v + 1)) * P + K₁ * A' * N +
        (K₁ * A' * P + K₁ * (2 * A ^ 4 * F ^ 2 * (v + 1)) * N) := by
        have : 0 ≤ K₁ * A' * P + K₁ * (2 * A ^ 4 * F ^ 2 * (v + 1)) * N := by positivity
        linarith
    _ = _ := by ring

/-- The constant of the freezing error. -/
def cE (d : ℕ) (A F M v : ℝ) : ℝ :=
  2 * (F * (d + 1) * (A ^ 6 + 1)) +
    M * F * (v + 1) * (2 * A ^ 4 * F ^ 2 * (v + 1) + (2 * A ^ 6 + A ^ 4 + A ^ 2 + 1))

/-- The error quantity at the translation `y`. -/
def eAt (m : Multipliers d L βs) (r δ : ℝ) (y : Torus d L) (ψ : L2 d L (n + 1))
    (D : Fin (n + 1) → Fin d → L2 d L (n + 1)) : ℝ :=
  (δ + δ⁻¹ * qy m r y) * ‖ψ‖ ^ 2 +
    (δ * (nw (ib L r y) ψ + ∑ i, nw (ib L r y) (D 0 i)) + δ⁻¹ * nw (ow m r y) ψ)

/-- **The freezing error at `y`** (2264-2349). -/
theorem norm_hE_le (W : Interaction d R) (hR : 0 ≤ R) (hL : 2 * R < L) {M : ℝ}
    (hM : ∀ x, |W.toFun x| ≤ M) {A F ρ v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ y : Torus d L, ∫ x, ib L (ρ + R) y x ≤ v) {m : Multipliers d L βs} {C₀ : ℝ}
    (hm : PB m C₀) {f₁ f₂ g₁ g₂ : CcSmooth d} (h1 : TestB f₁ A F ρ) (h2 : TestB f₂ A F ρ)
    (h3 : TestB g₁ A F ρ) (h4 : TestB g₂ A F ρ) (y : Torus d L) (ψ : sector d L (n + 2))
    (D : Fin (n + 2) → Fin d → L2 d L (n + 2)) {δ : ℝ} (hδ : 0 < δ) :
    ‖hE W m f₁ f₂ g₁ g₂ y ψ D‖ ≤
      cE d A F M v * eAt m (ρ + R) δ y (ψ : L2 d L (n + 2)) D := by
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (h1.2.1 0).1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans h1.1
  set r := ρ + R with hr
  set Q := qy m r y with hQ
  have hQ0 : 0 ≤ Q := qy_nonneg _ _ _
  set G := A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ with hG
  have nG : ‖G‖ ≤ A * (A * ‖ψ‖) :=
    (norm_annS_le _ _).trans (mul_le_mul ((norm_tf_le _ y).trans h4.1)
      ((norm_annS_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_tf_le _ y).trans h3.1)
        (norm_nonneg _))) (norm_nonneg _) hA0)
  have nχ : ∀ {f : CcSmooth d}, TestB f A F ρ →
      ‖(creS n (tf L f.toCc y) G : L2 d L (n + 1))‖ ^ 2 ≤ A ^ 6 * ‖ψ‖ ^ 2 := by
    intro f hf
    have e : ‖(creS n (tf L f.toCc y) G : L2 d L (n + 1))‖ = ‖creS n (tf L f.toCc y) G‖ := rfl
    have h : ‖creS n (tf L f.toCc y) G‖ ≤ A * (A * (A * ‖ψ‖)) :=
      (norm_creS_le _ _).trans (mul_le_mul ((norm_tf_le _ y).trans hf.1) nG (norm_nonneg _) hA0)
    rw [e]
    calc ‖creS n (tf L f.toCc y) G‖ ^ 2 ≤ (A * (A * (A * ‖ψ‖))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = A ^ 6 * ‖ψ‖ ^ 2 := by ring
  set N := nw (ib L r y) (ψ : L2 d L (n + 2)) with hN
  set T := ∑ i, nw (ib L r y) (D 0 i) with hT
  set O := nw (ow m r y) (ψ : L2 d L (n + 2)) with hO
  have hN0 : 0 ≤ N := nw_nonneg (ib_nonneg r y) _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => nw_nonneg (ib_nonneg r y) _
  have hO0 : 0 ≤ O := nw_nonneg (ow_nonneg m r y) _
  have hmono : ∀ φ : L2 d L (n + 2), nw (ib L ρ y) φ ≤ nw (ib L r y) φ :=
    nw_mono (bw_ib ρ y) (bw_ib r y) (ib_mono (by linarith) y)
  have o : ∀ {f f' : CcSmooth d}, TestB f A F ρ → TestB f' A F ρ →
      ‖oErr m f y (creS n (tf L f'.toCc y) G : L2 d L (n + 1)) (ψ : L2 d L (n + 2)) D‖ ≤
        F * (d + 1) * (A ^ 6 + 1) * ((δ + δ⁻¹ * Q) * ‖ψ‖ ^ 2 + δ * (N + T)) := by
    intro f f' hf hf'
    refine (norm_oErr_le hm f hf.2.1 hf.2.2 y _ _ D hδ).trans ?_
    have q1 : ∫ x, ib L ρ y x * dd m y x ^ 2 ≤ Q := qy_mono hm (by linarith : ρ ≤ r) y
    have q2 : nw (ib L ρ y) (ψ : L2 d L (n + 2)) + ∑ i, nw (ib L ρ y) (D 0 i) ≤ N + T :=
      add_le_add (hmono _) (Finset.sum_le_sum fun i _ => hmono _)
    have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
    calc F * (d + 1) * (δ⁻¹ * (∫ x, ib L ρ y x * dd m y x ^ 2) *
            ‖(creS n (tf L f'.toCc y) G : L2 d L (n + 1))‖ ^ 2 +
          δ * (nw (ib L ρ y) (ψ : L2 d L (n + 2)) + ∑ i, nw (ib L ρ y) (D 0 i)))
        ≤ F * (d + 1) * (δ⁻¹ * Q * (A ^ 6 * ‖ψ‖ ^ 2) + δ * (N + T)) := by
          gcongr
          exact nχ hf'
      _ ≤ F * (d + 1) * (δ⁻¹ * Q * (A ^ 6 * ‖ψ‖ ^ 2) + δ * (N + T)) +
          F * (d + 1) * (A ^ 6 * (δ * ‖ψ‖ ^ 2) + (δ + δ⁻¹ * Q) * ‖ψ‖ ^ 2 +
            A ^ 6 * (δ * (N + T))) := by
          have : 0 ≤ F * (d + 1) * (A ^ 6 * (δ * ‖ψ‖ ^ 2) + (δ + δ⁻¹ * Q) * ‖ψ‖ ^ 2 +
            A ^ 6 * (δ * (N + T))) := by positivity
          linarith
      _ = _ := by ring
  have hV := norm_vF_at_le W hR hL hM hv0 hv hm h1 h2 h3 h4 y ψ hδ
  set K₂ := M * F * (v + 1) * (2 * A ^ 4 * F ^ 2 * (v + 1) + (2 * A ^ 6 + A ^ 4 + A ^ 2 + 1))
    with hK₂
  have hK20 : 0 ≤ K₂ := by positivity
  set K₁ := F * (d + 1) * (A ^ 6 + 1) with hK₁
  have hK10 : 0 ≤ K₁ := by positivity
  have a1 := norm_add_le (oErr m f₁ y (creS n (tf L f₂.toCc y) G : L2 d L (n + 1))
      (ψ : L2 d L (n + 2)) D - oErr m f₂ y (creS n (tf L f₁.toCc y) G : L2 d L (n + 1))
      (ψ : L2 d L (n + 2)) D)
    (vF (fun _ => C.mulOp (uW W fun x => m.β x - m.β y)) (tf L f₁.toCc y) (tf L f₂.toCc y) G ψ)
  have a2 := norm_sub_le (oErr m f₁ y (creS n (tf L f₂.toCc y) G : L2 d L (n + 1))
      (ψ : L2 d L (n + 2)) D) (oErr m f₂ y (creS n (tf L f₁.toCc y) G : L2 d L (n + 1))
      (ψ : L2 d L (n + 2)) D)
  have b1 := o h1 h2
  have b2 := o h2 h1
  rw [hE, cE, eAt, ← hK₁, ← hK₂]
  have r1 : 0 ≤ K₁ * (δ⁻¹ * O) := by positivity
  have r2 : 0 ≤ K₂ * (δ * T) := by positivity
  have fin : K₁ * ((δ + δ⁻¹ * Q) * ‖ψ‖ ^ 2 + δ * (N + T)) +
      K₁ * ((δ + δ⁻¹ * Q) * ‖ψ‖ ^ 2 + δ * (N + T)) +
      K₂ * ((δ + δ⁻¹ * Q) * ‖ψ‖ ^ 2 + (δ * N + δ⁻¹ * O)) ≤
      (2 * K₁ + K₂) * ((δ + δ⁻¹ * Q) * ‖ψ‖ ^ 2 + (δ * (N + T) + δ⁻¹ * O)) := by
    linarith
  exact (a1.trans (add_le_add (a2.trans (add_le_add b1 b2)) hV)).trans fin

end NYMomentum.K

end
