module

public import NYMomentum.Lib.C.Compact
public import NYMomentum.Lib.C.GaussSum
public import NYMomentum.Defs.HighMass

/-!
# The projection onto the modes below a cutoff

`cut M ψ = P_M ψ` for `ψ` in a sector, where `P_M` keeps the Fourier modes with
`max_j |p_j| ≤ M`; the relation with `highMass` and the convergence as `M → ∞`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} {n : ℕ}

/-- The modes `K` with `max_j |p_j| ≤ M`. -/
@[expose] def modeSet (L : ℝ) (n : ℕ) (M : ℝ) : Set (Fin n → Mode d) :=
  {K | ∀ j, ‖momentum L (K j)‖ ≤ M}

theorem mem_modeSet {M : ℝ} {K : Fin n → Mode d} :
    K ∈ modeSet L n M ↔ ∀ j, ‖momentum L (K j)‖ ≤ M := Iff.rfl

theorem sqMom_eq (K : Fin n → Mode d) : C.sqMom L K = ∑ j, ‖momentum L (K j)‖ ^ 2 := by
  simp only [C.sqMom, EuclideanSpace.real_norm_sq_eq]

theorem modeSet_mono {M M' : ℝ} (h : M ≤ M') :
    (modeSet L n M : Set (Fin n → Mode d)) ⊆ modeSet L n M' :=
  fun _ hK j => (hK j).trans h

theorem modeSet_perm (M : ℝ) (σ : Equiv.Perm (Fin n)) (K : Fin n → Mode d) :
    K ∘ σ ∈ modeSet L n M ↔ K ∈ modeSet L n M :=
  ⟨fun h j => by simpa using h (σ.symm j), fun h j => h (σ j)⟩

variable [Fact (0 < L)]

/-- There are finitely many modes below the cutoff. -/
theorem finite_modeSet (M : ℝ) : (modeSet L n M : Set (Fin n → Mode d)).Finite := by
  refine (C.finite_sqMom_le (L := L) (n := n) (d := d) (n * M ^ 2)).subset fun K hK => ?_
  rw [Set.mem_ofPred_eq, sqMom_eq]
  calc ∑ j, ‖momentum L (K j)‖ ^ 2 ≤ ∑ _j : Fin n, M ^ 2 := by
        gcongr with j; exact hK j
    _ = n * M ^ 2 := by simp

theorem exists_cut (M : ℝ) (ψ : sector d L n) :
    ∃ f : sector d L n, (∀ K ∈ modeSet L n M, coeff (f : L2 d L n) K = coeff (ψ : L2 d L n) K) ∧
      ∀ K ∉ modeSet L n M, coeff (f : L2 d L n) K = 0 := by
  obtain ⟨f, hf, -, h1, h2⟩ := C.exists_truncation (ψ : L2 d L n) ψ.2 (finite_modeSet (L := L) M)
    (modeSet_perm M)
  exact ⟨⟨f, hf⟩, h1, h2⟩

/-- `P_M ψ`. -/
noncomputable def cut (M : ℝ) (ψ : sector d L n) : sector d L n := (exists_cut M ψ).choose

theorem coeff_cut_of_mem {M : ℝ} (ψ : sector d L n) {K : Fin n → Mode d}
    (hK : K ∈ modeSet L n M) : coeff (cut M ψ : L2 d L n) K = coeff (ψ : L2 d L n) K :=
  (exists_cut M ψ).choose_spec.1 K hK

theorem coeff_cut_of_notMem {M : ℝ} (ψ : sector d L n) {K : Fin n → Mode d}
    (hK : K ∉ modeSet L n M) : coeff (cut M ψ : L2 d L n) K = 0 :=
  (exists_cut M ψ).choose_spec.2 K hK

/-- `‖Q_M ψ‖² = highMass ψ M`. -/
theorem highMass_eq (ψ : sector d L n) (M : ℝ) :
    highMass (ψ : L2 d L n) M = ENNReal.ofReal (‖ψ - cut M ψ‖ ^ 2) := by
  classical
  have hs := C.hasSum_norm_coeff_sq ((ψ - cut M ψ : sector d L n) : L2 d L n)
  have h0 := tsum_subtype {K : Fin n → Mode d | ∃ j, M < ‖momentum L (K j)‖} (fun K =>
    ENNReal.ofReal (‖coeff (ψ : L2 d L n) K‖ ^ 2))
  refine h0.trans ?_
  change _ = ENNReal.ofReal (‖((ψ - cut M ψ : sector d L n) : L2 d L n)‖ ^ 2)
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  refine tsum_congr fun K => ?_
  rw [Submodule.coe_sub, C.coeff_sub]
  by_cases hK : K ∈ modeSet L n M
  · rw [coeff_cut_of_mem ψ hK, Set.indicator_of_notMem]
    · simp
    · rintro ⟨j, hj⟩; exact absurd (hK j) (not_le.2 hj)
  · rw [coeff_cut_of_notMem ψ hK, sub_zero, Set.indicator_of_mem]
    rw [mem_modeSet] at hK
    push Not at hK
    exact hK

/-- The bound in the form used for wave functions. -/
theorem norm_sub_cut_le {ψ : sector d L n} {M e : ℝ} (he : 0 ≤ e)
    (h : highMass (ψ : L2 d L n) M ≤ ENNReal.ofReal (e ^ 2)) : ‖ψ - cut M ψ‖ ≤ e := by
  rw [highMass_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact (sq_le_sq₀ (norm_nonneg _) he).1 h

theorem norm_cut_le (ψ : sector d L n) (M : ℝ) : ‖cut M ψ‖ ≤ ‖ψ‖ := by
  have h1 := C.hasSum_norm_coeff_sq (cut M ψ : L2 d L n)
  have h2 := C.hasSum_norm_coeff_sq (ψ : L2 d L n)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hasSum_le (fun K => ?_) h1 h2)
  by_cases hK : K ∈ modeSet L n M
  · rw [coeff_cut_of_mem ψ hK]
  · rw [coeff_cut_of_notMem ψ hK]; simp

theorem highMass_antitone (ψ : L2 d L n) : Antitone (highMass ψ) := by
  intro M M' h
  exact _root_.tsum_mono_subtype (s := {K : Fin n → Mode d | ∃ j, M' < ‖momentum L (K j)‖})
    (t := {K : Fin n → Mode d | ∃ j, M < ‖momentum L (K j)‖})
    (fun K => ENNReal.ofReal (‖coeff ψ K‖ ^ 2)) fun K ⟨j, hj⟩ => ⟨j, h.trans_lt hj⟩

/-- `Q_M ψ → 0`. -/
theorem tendsto_highMass (ψ : L2 d L n) : Tendsto (highMass ψ) atTop (𝓝 0) := by
  have hs : ∑' K, ENNReal.ofReal (‖coeff ψ K‖ ^ 2) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (C.hasSum_norm_coeff_sq ψ).summable]
    exact ENNReal.ofReal_ne_top
  have h1 := ENNReal.tendsto_tsum_compl_atTop_zero hs
  refine tendsto_order.2 ⟨fun a ha => absurd ha not_lt_zero, fun e he => ?_⟩
  obtain ⟨S, hS⟩ := ((tendsto_order.1 h1).2 e he).exists
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ K ∈ S, ∑ j, ‖momentum L (K j)‖ ≤ B :=
    ⟨∑ K ∈ S, ∑ j, ‖momentum L (K j)‖, fun K hK => Finset.single_le_sum
      (f := fun K : Fin n → Mode d => ∑ j, ‖momentum L (K j)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hK⟩
  filter_upwards [eventually_ge_atTop B] with M hM
  have hsub : {K : Fin n → Mode d | ∃ j, M < ‖momentum L (K j)‖} ⊆ {K | K ∉ S} := by
    rintro K ⟨j, hj⟩ hKS
    have h3 : ‖momentum L (K j)‖ ≤ ∑ j, ‖momentum L (K j)‖ := Finset.single_le_sum
      (f := fun j => ‖momentum L (K j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 := hB K hKS
    linarith
  exact lt_of_le_of_lt (_root_.tsum_mono_subtype
    (fun K => ENNReal.ofReal (‖coeff ψ K‖ ^ 2)) hsub) hS

theorem tendsto_cut (ψ : sector d L n) : Tendsto (fun M => cut M ψ) atTop (𝓝 ψ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_highMass (ψ : L2 d L n))
  have h2 := (Real.continuous_sqrt.tendsto _).comp h
  simp only [ENNReal.toReal_zero, Real.sqrt_zero] at h2
  refine h2.congr fun M => ?_
  simp only [Function.comp_apply]
  rw [highMass_eq, ENNReal.toReal_ofReal (by positivity), Real.sqrt_sq (norm_nonneg _),
    norm_sub_rev]

/-- Finitely many Fourier modes, i.e. a trigonometric polynomial. -/
@[expose] def IsTrig (ψ : sector d L n) : Prop :=
  ∃ M₀ : ℝ, ∀ K ∉ (modeSet L n M₀ : Set (Fin n → Mode d)), coeff (ψ : L2 d L n) K = 0

theorem isTrig_cut (M : ℝ) (ψ : sector d L n) : IsTrig (cut M ψ) :=
  ⟨M, fun _ hK => coeff_cut_of_notMem ψ hK⟩

theorem IsTrig.smul {ψ : sector d L n} (h : IsTrig ψ) (c : ℂ) : IsTrig (c • ψ) := by
  obtain ⟨M₀, h⟩ := h
  exact ⟨M₀, fun K hK => by rw [Submodule.coe_smul, C.coeff_smul, h K hK, mul_zero]⟩

/-- Normalized antisymmetric trigonometric polynomials are dense in the unit sphere. -/
theorem exists_isTrig_near {ψ : sector d L n} (hψ : ‖ψ‖ = 1) {e : ℝ} (he : 0 < e) :
    ∃ f : sector d L n, ‖f‖ = 1 ∧ IsTrig f ∧ dist f ψ < e := by
  have h1 : Tendsto (fun M => ((‖cut M ψ‖⁻¹ : ℝ) : ℂ) • cut M ψ) atTop (𝓝 ψ) := by
    have h := tendsto_cut ψ
    have h2 := (Complex.continuous_ofReal.tendsto _).comp
      (h.norm.inv₀ (by rw [hψ]; exact one_ne_zero))
    simpa [hψ] using h2.smul h
  have h3 : ∀ᶠ M in atTop, cut M ψ ≠ 0 :=
    (tendsto_cut ψ).eventually_ne (by rw [← norm_ne_zero_iff, hψ]; exact one_ne_zero)
  obtain ⟨M, h4, h5⟩ := ((h1.eventually (Metric.ball_mem_nhds ψ he)).and h3).exists
  refine ⟨_, ?_, (isTrig_cut M ψ).smul _, h4⟩
  rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h5)]

theorem exists_unit_isTrig (hd : 1 ≤ d) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    ∃ f : sector d L n, ‖f‖ = 1 ∧ IsTrig f := by
  obtain ⟨ψ, hψ⟩ := C.exists_sector_ne_zero hd L n
  have h : ‖((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hψ)]
  obtain ⟨f, h1, h2, -⟩ := exists_isTrig_near h one_pos
  exact ⟨f, h1, h2⟩

/-- A trigonometric polynomial has no mass at high modes. -/
theorem IsTrig.highMass_eq_zero {ψ : sector d L n} (h : IsTrig ψ) :
    ∃ M₀ : ℝ, ∀ M ≥ M₀, highMass (ψ : L2 d L n) M = 0 := by
  obtain ⟨M₀, h⟩ := h
  refine ⟨M₀, fun M hM => tsum_eq_zero_iff.2 fun ⟨K, j, hj⟩ => ?_⟩
  rw [h K fun hK => absurd (hK j) (not_le.2 (hM.trans_lt hj))]
  simp

end NYMomentum.H

end
