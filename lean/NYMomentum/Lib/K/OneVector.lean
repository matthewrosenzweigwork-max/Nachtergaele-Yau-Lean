module

public import NYMomentum.Lib.K.Repr

/-!
# The commutator with the Hamiltonian in one eigenvector

(2209-2366): for every eigenvector of `K_{N+2}` the averaged commutator with the Hamiltonian is small
relative to its norm, its number of particles per volume and its kinetic energy per volume,
uniformly in the sector and the eigenvalue.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ} {βs R : ℝ}

/-- Choice of the parameters of the freezing error. -/
theorem exists_params {K₀ v c ε : ℝ} (hK : 0 ≤ K₀) (hv : 0 ≤ v) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ δ > 0, ∃ M > 0, K₀ * δ ≤ ε / 4 ∧ K₀ * (δ * v + δ⁻¹ * (c * (M ^ 2)⁻¹)) ≤ ε / 2 := by
  set δ := ε / (4 * (K₀ + 1) * (v + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have e1 : δ * (4 * (K₀ + 1) * (v + 1)) = ε := by rw [hδ]; field_simp
  set t := K₀ * δ⁻¹ * c with ht
  have ht0 : 0 ≤ t := by positivity
  set M := 1 + 4 * t / ε with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith [show 0 ≤ 4 * t / ε by positivity]
  have hM0 : 0 < M := by linarith
  refine ⟨δ, hδ0, M, hM0, ?_, ?_⟩
  · have : 0 ≤ δ * (4 * (K₀ * v + v + 1)) := by positivity
    linarith
  · have a1 : K₀ * (δ * v) ≤ ε / 4 := by
      have : 0 ≤ δ * (4 * (K₀ + v + 1)) := by positivity
      linarith
    have a2 : t * (M ^ 2)⁻¹ ≤ ε / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h1 : M ≤ M ^ 2 := by nlinarith
      have h2 : ε / 4 * M = ε / 4 + t := by rw [hM]; field_simp
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε / 4)
      linarith
    calc K₀ * (δ * v + δ⁻¹ * (c * (M ^ 2)⁻¹)) = K₀ * (δ * v) + t * (M ^ 2)⁻¹ := by rw [ht]; ring
      _ ≤ _ := by linarith

section
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The size of a vector: norm, number of particles and kinetic energy per volume. -/
def sz (ψ : L2 d L n) (D : Fin n → Fin d → L2 d L n) : ℝ :=
  ‖ψ‖ ^ 2 + (L ^ d)⁻¹ * (n * ‖ψ‖ ^ 2 + ∑ j, ∑ i, ‖D j i‖ ^ 2)

/-- The frozen identity solved for the commutator. -/
theorem norm_sub_drift_le (W : Interaction d R) (hR : 0 ≤ R) (hL : 2 * R < L) {M₀ : ℝ}
    (hM₀ : ∀ x, |W.toFun x| ≤ M₀) {A : ℝ} (hβ : 0 < βs) {m : Multipliers d L βs} {C₀ : ℝ}
    (hm : PB m C₀) (hlow : ∀ x, βs ≤ m.β x) {f₁ f₂ g₁ g₂ : CcSmooth d} (h1 : TestB f₁ A A A)
    (h2 : TestB f₂ A A A) (h3 : TestB g₁ A A A) (h4 : TestB g₂ A A A) (b1 : InBox L f₁)
    (b2 : InBox L f₂) (b3 : InBox L g₁) (b4 : InBox L g₂) {δ : ℝ} (hδ : 0 < δ)
    {ψ : sector d L (n + 2)} {E : ℝ} (hE' : (ψ, (E : ℂ) • ψ) ∈ localGraph W m (n + 2))
    {D : Fin (n + 2) → Fin d → L2 d L (n + 2)} (hψ : IsMomentum (ψ : L2 d L (n + 2)) D)
    (y : Torus d L) :
    ‖hI W f₁ f₂ g₁ g₂ y ψ - conj (hI W g₁ g₂ f₁ f₂ y ψ) - Complex.I * ∑ i,
        (((m.ξ y).ofLp i / m.β y : ℝ) : ℂ) * dI f₁ f₂ g₁ g₂ i y ψ‖ ≤
      βs⁻¹ * (2 * cE d A A M₀ (vb d (A + R))) * eAt m (A + R) δ y (ψ : L2 d L (n + 2)) D := by
  have hb : 0 < m.β y := hβ.trans_le (hlow y)
  have hbc : (m.β y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have F := freeze_identity W hm b1 b2 b3 b4 y hE' hψ
  have v0 := vb_nonneg d (A + R)
  have e1 := norm_hE_le W hR hL hM₀ v0 (integral_ib_le (A + R)) hm h1 h2 h3 h4 y ψ D hδ
  have e2 := norm_hE_le W hR hL hM₀ v0 (integral_ib_le (A + R)) hm h3 h4 h1 h2 y ψ D hδ
  set G := cE d A A M₀ (vb d (A + R)) * eAt m (A + R) δ y (ψ : L2 d L (n + 2)) D
  set r := hE W m f₁ f₂ g₁ g₂ y ψ D - conj (hE W m g₁ g₂ f₁ f₂ y ψ D) with hr
  have hrn : ‖r‖ ≤ 2 * G := by
    refine (norm_sub_le _ _).trans ?_
    rw [RCLike.norm_conj]
    linarith
  have e3 : hI W f₁ f₂ g₁ g₂ y ψ - conj (hI W g₁ g₂ f₁ f₂ y ψ) - Complex.I * ∑ i,
        (((m.ξ y).ofLp i / m.β y : ℝ) : ℂ) * dI f₁ f₂ g₁ g₂ i y ψ = -((m.β y : ℂ)⁻¹ * r) := by
    have s : (m.β y : ℂ) * ∑ i, (((m.ξ y).ofLp i / m.β y : ℝ) : ℂ) * dI f₁ f₂ g₁ g₂ i y ψ =
        ∑ i, ((m.ξ y).ofLp i : ℂ) * dI f₁ f₂ g₁ g₂ i y ψ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      field_simp
    refine mul_left_cancel₀ hbc ?_
    rw [mul_neg, mul_inv_cancel_left₀ hbc, mul_sub, F, mul_left_comm, s]
    simp only [dI]
    ring
  rw [e3, norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb.le]
  calc (m.β y)⁻¹ * ‖r‖ ≤ βs⁻¹ * (2 * G) :=
        mul_le_mul (inv_anti₀ hβ (hlow y)) hrn (norm_nonneg _) (by positivity)
    _ = _ := by ring

end

/-- **The commutator with the Hamiltonian is small in every eigenvector** (2209-2366), for
multipliers bounded everywhere. -/
theorem eventually_bF_le_of_PB (W : Interaction d R) (hR : 0 ≤ R) (hβ : 0 < βs)
    {m : Multipliers d 1 βs} {C₀ : ℝ} (hm : PB m C₀) (hlow : ∀ x, βs ≤ m.β x)
    (f₁ f₂ g₁ g₂ : CcSmooth d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (_ : Fact (0 < L)) (n : ℕ) (ψ : sector d L (n + 2)) (E : ℝ)
      (D : Fin (n + 2) → Fin d → L2 d L (n + 2)),
      (ψ, (E : ℂ) • ψ) ∈ localGraph W (m.scale L) (n + 2) → IsMomentum (ψ : L2 d L (n + 2)) D →
      ‖bF W f₁ f₂ g₁ g₂ ψ‖ ≤ ε * sz (ψ : L2 d L (n + 2)) D := by
  obtain ⟨M₀, hM₀, hWb⟩ := exists_interaction_bound W
  obtain ⟨A₁, hA₁, t1⟩ := exists_testB f₁
  obtain ⟨A₂, hA₂, t2⟩ := exists_testB f₂
  obtain ⟨A₃, hA₃, t3⟩ := exists_testB g₁
  obtain ⟨A₄, hA₄, t4⟩ := exists_testB g₂
  set A := A₁ + A₂ + A₃ + A₄ with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨T1, D1, B1⟩ := t1 A (by linarith)
  obtain ⟨T2, D2, B2⟩ := t2 A (by linarith)
  obtain ⟨T3, D3, B3⟩ := t3 A (by linarith)
  obtain ⟨T4, D4, B4⟩ := t4 A (by linarith)
  set v := vb d (A + R) with hv
  have hv0 : 0 ≤ v := vb_nonneg _ _
  set K₀ := βs⁻¹ * (2 * cE d A A M₀ v) with hK₀
  have hK0 : 0 ≤ K₀ := by rw [hK₀, cE]; positivity
  obtain ⟨δ, hδ, M, hM, p1, p2⟩ := exists_params (K₀ := K₀) (v := v)
    (c := 2 * ((6 * C₀) ^ 2 * (v + 1) * v)) hK0 hv0 (by positivity) hε
  set cM := 1 + 2 * (2 * (1 + M)) ^ d * (v + 1) with hcM
  have hcM0 : 0 ≤ cM := by positivity
  obtain ⟨L₀, -, hom⟩ := om_scale_le hm (r := A + R) (by positivity)
    (ε := ε * δ / (4 * (K₀ + 1) * (cM + 1))) (by positivity)
  -- the drift
  set a : Fin d → Torus d 1 → ℝ := fun i x => (m.ξ x).ofLp i / m.β x with ha
  have ham : ∀ i, Measurable (a i) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp m.meas.2.1).div m.meas.2.2
  have hab : ∀ i x, |a i x| ≤ C₀ / βs := by
    intro i x
    have hb : 0 < m.β x := hβ.trans_le (hlow x)
    rw [ha, abs_div, abs_of_pos hb]
    have h1 : |(m.ξ x).ofLp i| ≤ C₀ := (PiLp.norm_apply_le (m.ξ x) i).trans (hm x).2.1
    exact div_le_div₀ ((abs_nonneg _).trans h1) h1 hβ (hlow x)
  have hdr : ∀ᶠ L : ℝ in atTop, ∀ i, ∀ (_ : Fact (0 < L)) (n : ℕ) (ψ : sector d L (n + 2)),
      ‖∫ y, (a i (C.scaleMap d L y) : ℂ) * dI f₁ f₂ g₁ g₂ i y ψ ∂nvol d L‖ ≤
        ε / (4 * (d + 1)) * ‖ψ‖ ^ 2 :=
    eventually_all.2 fun i => eventually_drift_le D1 D2 D3 D4 T1.2.2 T2.2.2 T3.2.2 T4.2.2 i (ham i)
      (hab i) (by positivity)
  filter_upwards [hdr, eventually_gt_atTop L₀, eventually_gt_atTop (2 * R), eventually_ge_atTop 1,
    eventually_gt_atTop (2 * (A + 1))] with L dr l1 l2 l3 l4 hF n ψ E D hE hD
  have hL0 : 0 < L := hF.out
  set mL := m.scale L with hmL
  have hmP : PB mL C₀ := hm.scale
  have hlowL : ∀ x, βs ≤ mL.β x := fun x => hlow _
  have hvL : ∀ y : Torus d L, ∫ x, ib L (A + R) y x ≤ v := integral_ib_le (A + R)
  set bI : Torus d L → ℂ := fun y => hI W f₁ f₂ g₁ g₂ y ψ - conj (hI W g₁ g₂ f₁ f₂ y ψ) with hbI
  have cbI : Continuous bI := (continuous_hI W f₁ f₂ g₁ g₂ ψ).sub
    (Complex.continuous_conj.comp (continuous_hI W g₁ g₂ f₁ f₂ ψ))
  have ibI : Integrable bI (nvol d L) :=
    cbI.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Measurable (C.scaleMap d L) := C.continuous_scaleMap.measurable
  have idr : ∀ i, Integrable (fun y : Torus d L => (a i (C.scaleMap d L y) : ℂ) *
      dI f₁ f₂ g₁ g₂ i y ψ) (nvol d L) := by
    intro i
    refine ((continuous_dI f₁ f₂ g₁ g₂ i ψ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).bdd_mul (c := C₀ / βs)
      (Complex.measurable_ofReal.comp ((ham i).comp hs)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Complex.norm_real]
    exact hab i _
  have isum : Integrable (fun y : Torus d L => Complex.I * ∑ i, (a i (C.scaleMap d L y) : ℂ) *
      dI f₁ f₂ g₁ g₂ i y ψ) (nvol d L) := (integrable_finsetSum _ fun i _ => idr i).const_mul _
  have ptw : ∀ y : Torus d L, ‖bI y - Complex.I * ∑ i, (a i (C.scaleMap d L y) : ℂ) *
      dI f₁ f₂ g₁ g₂ i y ψ‖ ≤ K₀ * eAt mL (A + R) δ y (ψ : L2 d L (n + 2)) D := fun y =>
    norm_sub_drift_le W hR l2 hWb hβ hmP hlowL T1 T2 T3 T4 (B1 L l4) (B2 L l4) (B3 L l4) (B4 L l4)
      hδ hE hD y
  have n1 : ‖∫ y, (bI y - Complex.I * ∑ i, (a i (C.scaleMap d L y) : ℂ) *
      dI f₁ f₂ g₁ g₂ i y ψ) ∂nvol d L‖ ≤
      K₀ * ∫ y, eAt mL (A + R) δ y (ψ : L2 d L (n + 2)) D ∂nvol d L := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((integrable_eAt hmP hv0 hvL δ _ D).const_mul K₀)
      (ae_of_all _ ptw)
  have n2 : ‖∑ i, ∫ y, (a i (C.scaleMap d L y) : ℂ) * dI f₁ f₂ g₁ g₂ i y ψ ∂nvol d L‖ ≤
      ε / 4 * ‖ψ‖ ^ 2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => dr i hF n ψ).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e : bF W f₁ f₂ g₁ g₂ ψ = (∫ y, (bI y - Complex.I * ∑ i, (a i (C.scaleMap d L y) : ℂ) *
      dI f₁ f₂ g₁ g₂ i y ψ) ∂nvol d L) + Complex.I *
      ∑ i, ∫ y, (a i (C.scaleMap d L y) : ℂ) * dI f₁ f₂ g₁ g₂ i y ψ ∂nvol d L := by
    rw [bF_eq_integral, integral_sub ibI isum, integral_const_mul,
      integral_finsetSum _ fun i _ => idr i, sub_add_cancel]
  have avg := avg_eAt_le l3 hmP hv0 hvL hδ hM hD
  set P := ‖ψ‖ ^ 2 with hP
  have hP0 : 0 ≤ P := sq_nonneg _
  set Q := (L ^ d)⁻¹ * ((((n + 1 : ℕ) : ℝ) + 1) * P + ∑ j, ∑ i, ‖D j i‖ ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have o1 := hom L l1
  have o0 := om_nonneg mL (A + R)
  have p3 : K₀ * (δ⁻¹ * (cM * om mL (A + R))) ≤ ε / 4 := by
    have o2 : om mL (A + R) * (4 * (K₀ + 1) * (cM + 1)) ≤ ε * δ := (le_div_iff₀ (by positivity)).1 o1
    have o3 : K₀ * (cM * om mL (A + R)) * 4 ≤ ε * δ := by
      have : 0 ≤ om mL (A + R) * (4 * (K₀ + cM + 1)) := by positivity
      linarith
    have o4 : K₀ * (δ⁻¹ * (cM * om mL (A + R))) = K₀ * (cM * om mL (A + R)) / δ := by
      field_simp
    rw [o4, div_le_iff₀ hδ]
    linarith
  have n3 : K₀ * ∫ y, eAt mL (A + R) δ y (ψ : L2 d L (n + 2)) D ∂nvol d L ≤
      ε / 2 * P + ε / 2 * Q := by
    refine (mul_le_mul_of_nonneg_left avg hK0).trans ?_
    have q1 : K₀ * (δ + δ⁻¹ * (cM * om mL (A + R))) ≤ ε / 2 := by linarith
    have q2 := mul_le_mul_of_nonneg_right q1 hP0
    have q3 := mul_le_mul_of_nonneg_right p2 hQ0
    calc _ = K₀ * (δ + δ⁻¹ * (cM * om mL (A + R))) * P +
          K₀ * (δ * v + δ⁻¹ * (2 * ((6 * C₀) ^ 2 * (v + 1) * v) * (M ^ 2)⁻¹)) * Q := by ring
      _ ≤ _ := add_le_add q2 q3
  have hszz : sz (ψ : L2 d L (n + 2)) D = P + Q := by
    rw [sz, hQ, hP]
    have e5 : ‖(ψ : L2 d L (n + 2))‖ = ‖ψ‖ := rfl
    rw [e5]
    push_cast
    ring
  rw [hszz, e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have h0 : 0 ≤ ε * P := by positivity
  have h1 : 0 ≤ ε * Q := by positivity
  linarith [n1.trans n3]

/-- **The commutator with the Hamiltonian is small in every eigenvector** (2209-2366). -/
theorem eventually_bF_le (W : Interaction d R) (hR : 0 ≤ R) (hβ : 0 < βs) (m : Multipliers d 1 βs)
    (f₁ f₂ g₁ g₂ : CcSmooth d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (_ : Fact (0 < L)) (n : ℕ) (ψ : sector d L (n + 2)) (E : ℝ)
      (D : Fin (n + 2) → Fin d → L2 d L (n + 2)),
      (ψ, (E : ℂ) • ψ) ∈ localGraph W (m.scale L) (n + 2) → IsMomentum (ψ : L2 d L (n + 2)) D →
      ‖bF W f₁ f₂ g₁ g₂ ψ‖ ≤ ε * sz (ψ : L2 d L (n + 2)) D := by
  obtain ⟨m', C₀, -, hm, hlow, hg⟩ := exists_repr m
  filter_upwards [eventually_bF_le_of_PB W hR hβ hm hlow f₁ f₂ g₁ g₂ hε] with L h hF n ψ E D hE hD
  exact h hF n ψ E D (by rw [hg L W (n + 2)]; exact hE) hD

end NYMomentum.K

end
