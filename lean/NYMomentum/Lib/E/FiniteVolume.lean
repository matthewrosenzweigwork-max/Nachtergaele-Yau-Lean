module

public import NYMomentum.Lib.E.PureBound

/-!
# The approximate equation in finite volume

For every density matrix, the triangular time average satisfies (eq:weak) up to an error controlled
by its momentum measure.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- Expectation in the evolved sector component. -/
def qE (W : Interaction d R) (X : Op d L) (n : ℕ) (ψ : sector d L n) (t : ℝ) : ℂ :=
  ⟪(lp.single 2 n (sectorPropagator W n t ψ) : Fock d L),
    X (lp.single 2 n (sectorPropagator W n t ψ))⟫_ℂ

/-- `qE` is bounded by the squared norm. -/
theorem norm_qE_le (W : Interaction d R) (X : Op d L) (n : ℕ) (ψ : sector d L n) (t : ℝ) :
    ‖qE W X n ψ t‖ ≤ ‖X‖ * ‖ψ‖ ^ 2 := by
  have hn : ‖(lp.single 2 n (sectorPropagator W n t ψ) : Fock d L)‖ = ‖ψ‖ :=
    ((A.sectorIncl d L n).norm_map _).trans (H.norm_sectorPropagator W t ψ)
  calc _ ≤ ‖(lp.single 2 n (sectorPropagator W n t ψ) : Fock d L)‖ *
        (‖X‖ * ‖(lp.single 2 n (sectorPropagator W n t ψ) : Fock d L)‖) :=
        (norm_inner_le_norm _ _).trans (by gcongr; exact X.le_opNorm _)
    _ = _ := by rw [hn]; ring

/-- `qE` is continuous in time. -/
theorem continuous_qE (W : Interaction d R) (X : Op d L) (n : ℕ) (ψ : sector d L n) :
    Continuous (qE W X n ψ) := by
  have h : Continuous fun t => (lp.single 2 n (sectorPropagator W n t ψ) : Fock d L) :=
    (A.sectorIncl d L n).continuous.comp (H.continuous_sectorPropagator W ψ)
  exact h.inner (X.continuous.comp h)

/-- Squared norms of the sector components. -/
theorem hasSum_norm_sq (v : Fock d L) : HasSum (fun n => ‖v n‖ ^ 2) (‖v‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by simp) v
  simpa using h

/-- The squared norms of all the sector components are summable. -/
theorem hasSum_norm_sq_prod {ι : Type} {v : ι → Fock d L} (hn : HasSum (fun i => ‖v i‖ ^ 2) 1) :
    HasSum (fun p : ι × ℕ => ‖v p.1 p.2‖ ^ 2) 1 := by
  have hs : Summable fun p : ι × ℕ => ‖v p.1 p.2‖ ^ 2 := by
    refine (summable_prod_of_nonneg fun p => by positivity).2 ⟨fun i => (hasSum_norm_sq (v i)).summable,
      hn.summable.congr fun i => ?_⟩
    exact ((hasSum_norm_sq (v i)).tsum_eq).symm
  have h1 := hs.hasSum.prod_fiberwise fun i => hasSum_norm_sq (v i)
  rw [← h1.unique hn]
  exact hs.hasSum

/-- **Expectations in the evolved state** as sums over the sector components. -/
theorem hasSum_qE (W : Interaction d R) {Γ : DensityMatrix d L} {ι : Type} {v : ι → Fock d L}
    (hn : HasSum (fun i => ‖v i‖ ^ 2) 1)
    (hv : ∀ X : Op d L, HasSum (fun i => ⟪v i, X (v i)⟫_ℂ) (st Γ X)) {X : Op d L} (hX : OD X)
    (t : ℝ) : HasSum (fun p : ι × ℕ => qE W X p.2 (v p.1 p.2) t) (st (Γ.evolve W t) X) := by
  have hs : Summable fun p : ι × ℕ => qE W X p.2 (v p.1 p.2) t :=
    Summable.of_norm_bounded ((hasSum_norm_sq_prod hn).summable.mul_left ‖X‖) fun p =>
      norm_qE_le W X p.2 (v p.1 p.2) t
  have h1 := hs.hasSum.prod_fiberwise (g := fun i =>
    ⟪propagator W t (v i), X (propagator W t (v i))⟫_ℂ) fun i => by
      refine (hX.hasSum (propagator W t (v i))).congr_fun fun n => ?_
      simp only [A.propagator_apply]
      rfl
  rw [← h1.unique (hasSum_evolve W hv t X)]
  exact hs.hasSum

/-- **Expectations in the time average** as sums over the sector components. -/
theorem hasSum_mix (κ : Measure ℝ) [IsProbabilityMeasure κ] (W : Interaction d R)
    {Γ : DensityMatrix d L} {ι : Type} [Countable ι] {v : ι → Fock d L}
    (hn : HasSum (fun i => ‖v i‖ ^ 2) 1)
    (hv : ∀ X : Op d L, HasSum (fun i => ⟪v i, X (v i)⟫_ℂ) (st Γ X)) {X : Op d L} (hX : OD X) :
    HasSum (fun p : ι × ℕ => ∫ t, qE W X p.2 (v p.1 p.2) t ∂κ) (st (mix κ Γ W) X) := by
  have hi : ∀ p : ι × ℕ, Integrable (qE W X p.2 (v p.1 p.2)) κ := fun p =>
    Integrable.of_bound (continuous_qE W X _ _).aestronglyMeasurable _
      (ae_of_all _ (norm_qE_le W X _ _))
  have h := hasSum_integral_of_summable_integral_norm hi (by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun t => norm_nonneg _)
      (fun p => ?_) ((hasSum_norm_sq_prod hn).summable.mul_left ‖X‖)
    calc ∫ t, ‖qE W X p.2 (v p.1 p.2) t‖ ∂κ ≤ ∫ _, ‖X‖ * ‖v p.1 p.2‖ ^ 2 ∂κ :=
          integral_mono (hi p).norm (integrable_const _) (norm_qE_le W X _ _)
      _ = _ := by simp)
  rw [st_mix]
  rwa [show (fun t => ∑' p : ι × ℕ, qE W X p.2 (v p.1 p.2) t) = fun t => st (Γ.evolve W t) X from
    funext fun t => (hasSum_qE W hn hv hX t).tsum_eq] at h

/-- The error functional is measurable in time. -/
theorem measurable_ev (W : Interaction d R) (e : Space d → ℝ) (n : ℕ) (ψ : sector d L n) :
    Measurable fun t => ev e (lp.single 2 n (sectorPropagator W n t ψ) : Fock d L) := by
  refine (Measurable.tsum fun k => ?_).const_mul _
  exact ((Complex.continuous_re.comp
    (continuous_qE W (occupation L k) n ψ)).measurable.ennreal_ofReal).mul_const _

/-- The error functional summed over the sector components. -/
theorem tsum_ev (W : Interaction d R) {Γ : DensityMatrix d L} {ι : Type} {v : ι → Fock d L}
    (hn : HasSum (fun i => ‖v i‖ ^ 2) 1)
    (hv : ∀ X : Op d L, HasSum (fun i => ⟪v i, X (v i)⟫_ℂ) (st Γ X)) {e : Space d → ℝ}
    (he : Continuous e) (t : ℝ) :
    ∑' p : ι × ℕ, ev e (lp.single 2 p.2 (sectorPropagator W p.2 t (v p.1 p.2)) : Fock d L) =
      ∫⁻ q, ENNReal.ofReal (e q) ∂(Γ.evolve W t).momentumMeasure := by
  rw [lintegral_momentumMeasure _ he]
  unfold ev
  rw [ENNReal.tsum_mul_left, _root_.tsum_comm]
  congr 1
  refine tsum_congr fun k => ?_
  rw [ENNReal.tsum_mul_right]
  congr 1
  have h1 := Complex.hasSum_re (hasSum_qE W hn hv (OD_occupation k) t)
  rw [st_occupation, Complex.ofReal_re] at h1
  rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ h1.summable]
  · rfl
  · intro p
    have h2 : qE W (occupation L k) p.2 (v p.1 p.2) t = ((‖annihilation (pw L k)
        (lp.single 2 p.2 (sectorPropagator W p.2 t (v p.1 p.2)) : Fock d L)‖ ^ 2 : ℝ) : ℂ) := by
      rw [qE]
      refine (ContinuousLinearMap.adjoint_inner_right _ _ _).trans
        ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (annihilation (pw L k) (lp.single 2 p.2
          (sectorPropagator W p.2 t (v p.1 p.2)) : Fock d L))).trans ?_)
      norm_cast
    rw [h2, Complex.ofReal_re]
    positivity

/-- The left side of (eq:weak) at the scale `η`. -/
def weakL (θ : Word d → ℂ) (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : CcSmooth d) : ℂ :=
  kinTerm θ f₁ f₂ g₁ g₂
    + (pairTerm θ W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc
        - conj (pairTerm θ W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc))
    + (thirdTerm θ W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc
        - conj (thirdTerm θ W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc))

/-- The operator `xOp` conserves the particle number. -/
theorem OD_xOp (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : CcSmooth d) (r : ℝ) : OD (xOp L W φ η f₁ f₂ g₁ g₂ r) :=
  ((((((OD_pOp _ _ _ _).neg.sub (OD_pOp _ _ _ _)).add (OD_pOp _ _ _ _)).add
    (OD_pOp _ _ _ _)).smul _)).add ((OD_tOp W φ η _ _ _ _ r).sub (OD_tOp W φ η _ _ _ _ r).adjoint)

/-- `xOp` vanishes on the sectors with less than two particles. -/
theorem xOp_low (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : CcSmooth d) (r : ℝ) {n : ℕ} (hn : n < 2) (ψ : sector d L n) :
    ⟪(lp.single 2 n ψ : Fock d L), xOp L W φ η f₁ f₂ g₁ g₂ r (lp.single 2 n ψ)⟫_ℂ = 0 := by
  have h : ⟪(lp.single 2 n ψ : Fock d L), (tOp L W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc r).adjoint
      (lp.single 2 n ψ)⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, tOp_low _ _ _ _ _ _ _ _ hn,
      map_zero]
  rw [← matF_apply, xOp, kOp, map_add, map_sub, map_smul, map_add, map_add, map_sub, map_neg]
  simp only [matF_apply, h, tOp_low _ _ _ _ _ _ _ _ hn, pOp_low _ _ _ _ hn]
  simp

/-- The expectation of `xOp`. -/
theorem st_xOp (Γ : DensityMatrix d L) (W : Interaction d R) (φ : Mollifier d)
    (η : {η : ℝ // 0 < η}) (f₁ f₂ g₁ g₂ : CcSmooth d) {r : ℝ}
    (hf : ∀ z : Space d, r ≤ ‖z‖ → f₁.toCc.1 z = 0 ∧ (W.mulAt z f₁.toCc).1 = 0 ∧
      (W.mulAt z f₂.toCc).1 = 0)
    (hg : ∀ z : Space d, r ≤ ‖z‖ → g₁.toCc.1 z = 0 ∧ (W.mulAt z g₁.toCc).1 = 0 ∧
      (W.mulAt z g₂.toCc).1 = 0) :
    st Γ (xOp L W φ η f₁ f₂ g₁ g₂ r) = weakL Γ.avgWord W φ η f₁ f₂ g₁ g₂ := by
  rw [xOp, map_add, map_sub, st_adjoint, st_tOp Γ W φ η _ _ hf, st_tOp Γ W φ η _ _ hg, st_kOp,
    weakL, map_add]
  ring

/-- **The approximate equation in finite volume.** -/
theorem finite_volume (W : Interaction d R) (φ : Mollifier d) (f₁ f₂ g₁ g₂ : CcSmooth d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : {η : ℝ // 0 < η}, ∃ L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], L₀ < L →
      ∀ (Γ : DensityMatrix d L) (a h : ℝ) [IsProbabilityMeasure (unif a h)]
        [IsProbabilityMeasure (unif (a + h) h)] [IsProbabilityMeasure (tent a h)], 0 < h →
      ∀ δ : ℝ, 0 < δ →
      ‖weakL (mix (tent a h) Γ W).avgWord W φ η f₁ f₂ g₁ g₂ - Complex.I * (h : ℂ)⁻¹ *
          (pairFn (mix (unif (a + h) h) Γ W).avgWord f₁.toCc f₂.toCc g₁.toCc g₂.toCc -
            pairFn (mix (unif a h) Γ W).avgWord f₁.toCc f₂.toCc g₁.toCc g₂.toCc)‖ₑ ≤
        ENNReal.ofReal C * (ENNReal.ofReal δ +
          ∫⁻ p, ENNReal.ofReal (eD φ η δ p) ∂(mix (tent a h) Γ W).momentumMeasure) := by
  obtain ⟨r₁, -, -, -, hr₁⟩ := exists_radius W f₁.toCc f₂.toCc
  obtain ⟨r₂, -, -, -, hr₂⟩ := exists_radius W g₁.toCc g₂.toCc
  set r := max r₁ r₂
  have hf := fun (z : Space d) (hz : r ≤ ‖z‖) => hr₁ z ((le_max_left _ _).trans hz)
  have hg := fun (z : Space d) (hz : r ≤ ‖z‖) => hr₂ z ((le_max_right _ _).trans hz)
  obtain ⟨C, hC, hcmp⟩ := compare_vector W φ f₁ f₂ g₁ g₂ hf hg
  refine ⟨C, hC, fun η => ?_⟩
  obtain ⟨L₀, hcmp⟩ := hcmp η
  -- supports in the cube
  have hsupp : ∀ f : Cc d, ∃ ρ : ℝ, ∀ L : ℝ, ρ < L → Function.support f.1 ⊆ cube d L := by
    intro f
    obtain ⟨ρ, hρ⟩ := f.2.2.isCompact.isBounded.subset_closedBall (0 : Space d)
    refine ⟨2 * ρ, fun L hL x hx => mem_cube_of_norm_lt ?_⟩
    have := hρ (subset_tsupport _ hx)
    rw [mem_closedBall_zero_iff] at this
    linarith
  have hsupp' : ∀ f : CcSmooth d, ∃ ρ : ℝ, ∀ L : ℝ, ρ < L →
      Function.support f.toCc.1 ⊆ cube d L ∧ Function.support f.lap.1 ⊆ cube d L := by
    intro f
    obtain ⟨ρ, hρ⟩ := hsupp f.toCc
    obtain ⟨ρ', hρ'⟩ := hsupp f.lap
    exact ⟨max ρ ρ', fun L hL => ⟨hρ L ((le_max_left _ _).trans_lt hL),
      hρ' L ((le_max_right _ _).trans_lt hL)⟩⟩
  obtain ⟨ρ₁, h₁⟩ := hsupp' f₁
  obtain ⟨ρ₂, h₂⟩ := hsupp' f₂
  obtain ⟨ρ₃, h₃⟩ := hsupp' g₁
  obtain ⟨ρ₄, h₄⟩ := hsupp' g₂
  refine ⟨max L₀ (max (max ρ₁ ρ₂) (max ρ₃ ρ₄)), fun L _ hL Γ a h _ _ _ hh δ hδ => ?_⟩
  simp only [max_lt_iff] at hL
  obtain ⟨hL0, ⟨hL1, hL2⟩, hL3, hL4⟩ := hL
  have hs : ∀ f ∈ [f₁, f₂, g₁, g₂], Function.support f.toCc.1 ⊆ cube d L ∧
      Function.support f.lap.1 ⊆ cube d L := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [h₁ L hL1, h₂ L hL2, h₃ L hL3, h₄ L hL4]
  obtain ⟨ι, _, v, hn, hv⟩ := exists_vec Γ
  set X := xOp L W φ η f₁ f₂ g₁ g₂ r
  set P := pOp L f₁.toCc f₂.toCc g₁.toCc g₂.toCc
  have hX : ∀ Γ' : DensityMatrix d L, st Γ' X = weakL Γ'.avgWord W φ η f₁ f₂ g₁ g₂ :=
    fun Γ' => st_xOp Γ' W φ η f₁ f₂ g₁ g₂ hf hg
  have hD := (hasSum_mix (tent a h) W hn hv (OD_xOp W φ η f₁ f₂ g₁ g₂ r)).sub
    (((hasSum_mix (unif (a + h) h) W hn hv (OD_pOp f₁.toCc f₂.toCc g₁.toCc g₂.toCc)).sub
      (hasSum_mix (unif a h) W hn hv (OD_pOp f₁.toCc f₂.toCc g₁.toCc g₂.toCc))).mul_left
        (Complex.I * (h : ℂ)⁻¹))
  rw [hX, st_pOp, st_pOp] at hD
  -- the bound for one component
  have hone : ∀ p : ι × ℕ, ‖(∫ t, qE W X p.2 (v p.1 p.2) t ∂tent a h) - Complex.I * (h : ℂ)⁻¹ *
      ((∫ t, qE W P p.2 (v p.1 p.2) t ∂unif (a + h) h) -
        ∫ t, qE W P p.2 (v p.1 p.2) t ∂unif a h)‖ₑ ≤
      ENNReal.ofReal C * (ENNReal.ofReal δ * ENNReal.ofReal (‖v p.1 p.2‖ ^ 2) +
        ∫⁻ t, ev (eD φ η δ)
          (lp.single 2 p.2 (sectorPropagator W p.2 t (v p.1 p.2)) : Fock d L) ∂tent a h) := by
    rintro ⟨i, n⟩
    by_cases hlow : n < 2
    · have e1 : ∀ t, qE W X n (v i n) t = 0 := fun t => xOp_low W φ η f₁ f₂ g₁ g₂ r hlow _
      have e2 : ∀ t, qE W P n (v i n) t = 0 := fun t => pOp_low _ _ _ _ hlow _
      simp only [e1, e2, integral_zero, sub_zero, mul_zero, eNorm_zero]
      exact zero_le
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hlow)
      simp only
      set ψ : sector d L (m + 2) := v i (m + 2)
      have hdu := duhamel W f₁ f₂ g₁ g₂ hs a hh ψ
      obtain ⟨cb, K, hK, hb⟩ := bF_form W f₁ f₂ g₁ g₂ L m
      have ib : Integrable (fun t => bF W f₁ f₂ g₁ g₂ (sectorPropagator W (m + 2) t ψ))
          (tent a h) :=
        Integrable.of_bound (cb.comp (H.continuous_sectorPropagator W ψ)).aestronglyMeasurable
          (K * ‖ψ‖ ^ 2) (ae_of_all _ fun t => (hb _).trans_eq (by rw [H.norm_sectorPropagator]))
      have iq : Integrable (qE W X (m + 2) ψ) (tent a h) :=
        Integrable.of_bound (continuous_qE W X _ _).aestronglyMeasurable _
          (ae_of_all _ (norm_qE_le W X _ _))
      have e3 : (∫ t, qE W X (m + 2) ψ t ∂tent a h) - Complex.I * (h : ℂ)⁻¹ *
          ((∫ t, qE W P (m + 2) ψ t ∂unif (a + h) h) - ∫ t, qE W P (m + 2) ψ t ∂unif a h) =
          ∫ t, (qE W X (m + 2) ψ t - bF W f₁ f₂ g₁ g₂ (sectorPropagator W (m + 2) t ψ))
            ∂tent a h := by
        rw [integral_sub iq ib, hdu]
        rfl
      rw [e3]
      calc ‖∫ t, (qE W X (m + 2) ψ t - bF W f₁ f₂ g₁ g₂ (sectorPropagator W (m + 2) t ψ))
            ∂tent a h‖ₑ
          ≤ ∫⁻ t, ‖qE W X (m + 2) ψ t - bF W f₁ f₂ g₁ g₂ (sectorPropagator W (m + 2) t ψ)‖ₑ
            ∂tent a h := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ t, ENNReal.ofReal C * (ENNReal.ofReal δ * ENNReal.ofReal (‖ψ‖ ^ 2) +
            ev (eD φ η δ) (lp.single 2 (m + 2) (sectorPropagator W (m + 2) t ψ) : Fock d L))
              ∂tent a h := by
            refine lintegral_mono fun t => ?_
            have h5 := hcmp L hL0 m (sectorPropagator W (m + 2) t ψ) δ hδ
            rwa [H.norm_sectorPropagator] at h5
        _ = _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
              lintegral_const, measure_univ, mul_one]
  rw [← hD.tsum_eq]
  refine (eNorm_tsum_le_tsum_eNorm).trans ((tsum_le_tsum hone).trans (le_of_eq ?_))
  rw [ENNReal.tsum_mul_left, _root_.tsum_add, ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) (hasSum_norm_sq_prod hn).summable,
    (hasSum_norm_sq_prod hn).tsum_eq, ENNReal.ofReal_one, mul_one,
    ← lintegral_tsum fun p => (measurable_ev W _ _ _).aemeasurable,
    lintegral_momentumMeasure_mix (tent a h) Γ W
      (continuous_eD φ η δ).measurable.ennreal_ofReal]
  simp_rw [tsum_ev W hn hv (continuous_eD φ η δ)]

end NYMomentum.E

end
