module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import NYMomentum.Defs.Jet

/-!
# Duality for the jet operator

A smooth row vector annihilating the jets `(Δ₁F,…,ΔₙF, ∇₁F,…,∇ₙF, F)` of a family `F` which is
total on an open set vanishes identically: integrate by parts and test with polynomials.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

public section

namespace NYMomentum.D

variable {d n : ℕ}

/-- The index set of the jet components. -/
abbrev JetIdx (n d : ℕ) := Fin n ⊕ (Fin n × Fin d) ⊕ Unit

/-- The coordinate direction of particle `j` and component `i`. -/
abbrev dirv (j : Fin n) (i : Fin d) : Fin n → Fin d → ℝ := Pi.single j (Pi.single i 1)

/-- Derivative in a fixed direction. -/
@[expose] noncomputable def dd (w : Fin n → Fin d → ℝ) (F : (Fin n → Fin d → ℝ) → ℂ)
    (x : Fin n → Fin d → ℝ) : ℂ :=
  fderiv ℝ F x w

/-- The jet of a function of the real coordinates. -/
@[expose] noncomputable def jetR (F : (Fin n → Fin d → ℝ) → ℂ) (x : Fin n → Fin d → ℝ) :
    JetIdx n d → ℂ
  | .inl j => ∑ i, dd (dirv j i) (dd (dirv j i) F) x
  | .inr (.inl (j, i)) => dd (dirv j i) F x
  | .inr (.inr ()) => F x

/-- Directional derivatives of smooth functions are smooth. -/
theorem contDiff_dd (w : Fin n → Fin d → ℝ) {F : (Fin n → Fin d → ℝ) → ℂ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (dd w F) :=
  (hF.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- The components of the jet of a smooth function are smooth. -/
theorem contDiff_jetR {F : (Fin n → Fin d → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (c : JetIdx n d) :
    ContDiff ℝ ∞ fun x => jetR F x c := by
  rcases c with j | ⟨j, i⟩ | u
  · exact ContDiff.sum fun i _ => contDiff_dd _ (contDiff_dd _ hF)
  · exact contDiff_dd _ hF
  · exact hF

/-- Differentiation does not enlarge the support. -/
theorem tsupport_dd_subset (w : Fin n → Fin d → ℝ) (F : (Fin n → Fin d → ℝ) → ℂ) :
    tsupport (dd w F) ⊆ tsupport F :=
  tsupport_fderiv_apply_subset ℝ w

/-- Differentiation preserves compact support. -/
theorem hasCompactSupport_dd (w : Fin n → Fin d → ℝ) {F : (Fin n → Fin d → ℝ) → ℂ}
    (hF : HasCompactSupport F) : HasCompactSupport (dd w F) :=
  hF.of_isClosed_subset (isClosed_tsupport _) (tsupport_dd_subset w F)

/-- Integration by parts against a compactly supported smooth function. -/
theorem integral_mul_dd (w : Fin n → Fin d → ℝ) {χ g : (Fin n → Fin d → ℝ) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hg : ContDiff ℝ ∞ g) :
    ∫ x, χ x * dd w g x = -∫ x, dd w χ x * g x := by
  have h1 : Integrable fun x => dd w χ x * g x :=
    ((contDiff_dd w hχ).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_dd w hχc).mul_right
  have h2 : Integrable fun x => χ x * dd w g x :=
    (hχ.continuous.mul (contDiff_dd w hg).continuous).integrable_of_hasCompactSupport
      hχc.mul_right
  have h3 : Integrable fun x => χ x * g x :=
    (hχ.continuous.mul hg.continuous).integrable_of_hasCompactSupport hχc.mul_right
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ => hχ.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

/-- The formal adjoint of `g ↦ ∑ c, v c * (jet g) c`, applied to `χ`. -/
@[expose] noncomputable def jetAdj (v : JetIdx n d → (Fin n → Fin d → ℝ) → ℂ)
    (χ : (Fin n → Fin d → ℝ) → ℂ) (x : Fin n → Fin d → ℝ) : ℂ :=
  (∑ j, ∑ i, dd (dirv j i) (dd (dirv j i) (fun y => χ y * v (.inl j) y)) x)
    - (∑ p : Fin n × Fin d, dd (dirv p.1 p.2) (fun y => χ y * v (.inr (.inl p)) y) x)
    + χ x * v (.inr (.inr ())) x

section Adjoint

variable {v : JetIdx n d → (Fin n → Fin d → ℝ) → ℂ} {χ : (Fin n → Fin d → ℝ) → ℂ}

/-- The adjoint is continuous. -/
theorem continuous_jetAdj (hv : ∀ c, ContDiff ℝ ∞ (v c)) (hχ : ContDiff ℝ ∞ χ) :
    Continuous (jetAdj v χ) := by
  refine ((continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_).sub
    (continuous_finsetSum _ fun p _ => ?_)).add (hχ.mul (hv _)).continuous
  · exact (contDiff_dd _ (contDiff_dd _ (hχ.mul (hv _)))).continuous
  · exact (contDiff_dd _ (hχ.mul (hv _))).continuous

/-- The adjoint is supported in the support of the test function. -/
theorem jetAdj_eq_zero_of_notMem {x : Fin n → Fin d → ℝ} (hx : x ∉ tsupport χ) :
    jetAdj v χ x = 0 := by
  have h0 : ∀ (w : Fin n → Fin d → ℝ) (c : JetIdx n d),
      x ∉ tsupport (dd w fun y => χ y * v c y) := fun w c h =>
    hx (tsupport_mul_subset_left (tsupport_dd_subset w _ h))
  have h1 : ∀ (w : Fin n → Fin d → ℝ) (c : JetIdx n d),
      dd w (fun y => χ y * v c y) x = 0 := fun w c => image_eq_zero_of_notMem_tsupport (h0 w c)
  have h2 : ∀ (w : Fin n → Fin d → ℝ) (c : JetIdx n d),
      dd w (dd w fun y => χ y * v c y) x = 0 := fun w c =>
    image_eq_zero_of_notMem_tsupport fun h => h0 w c (tsupport_dd_subset w _ h)
  have h3 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp [jetAdj, h1, h2, h3]

/-- The defining duality of the adjoint. -/
theorem integral_jetAdj_mul (hv : ∀ c, ContDiff ℝ ∞ (v c)) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {g : (Fin n → Fin d → ℝ) → ℂ} (hg : ContDiff ℝ ∞ g) :
    ∫ x, χ x * ∑ c, v c x * jetR g x c = ∫ x, jetAdj v χ x * g x := by
  have hψ : ∀ c, ContDiff ℝ ∞ fun y => χ y * v c y := fun c => hχ.mul (hv c)
  have hψc : ∀ c, HasCompactSupport fun y => χ y * v c y := fun c => hχc.mul_right
  have hint : ∀ {a b : (Fin n → Fin d → ℝ) → ℂ}, Continuous a → HasCompactSupport a →
      Continuous b → Integrable fun x => a x * b x := fun ha hac hb =>
    (ha.mul hb).integrable_of_hasCompactSupport hac.mul_right
  have hA : ∀ j i, Integrable fun x => (χ x * v (.inl j) x) * dd (dirv j i) (dd (dirv j i) g) x :=
    fun j i => hint (hψ _).continuous (hψc _) (contDiff_dd _ (contDiff_dd _ hg)).continuous
  have hA' : ∀ j i, Integrable fun x =>
      dd (dirv j i) (dd (dirv j i) fun y => χ y * v (.inl j) y) x * g x :=
    fun j i => hint (contDiff_dd _ (contDiff_dd _ (hψ _))).continuous
      (hasCompactSupport_dd _ (hasCompactSupport_dd _ (hψc _))) hg.continuous
  have hB : ∀ p : Fin n × Fin d, Integrable fun x =>
      (χ x * v (.inr (.inl p)) x) * dd (dirv p.1 p.2) g x :=
    fun p => hint (hψ _).continuous (hψc _) (contDiff_dd _ hg).continuous
  have hB' : ∀ p : Fin n × Fin d, Integrable fun x =>
      dd (dirv p.1 p.2) (fun y => χ y * v (.inr (.inl p)) y) x * g x :=
    fun p => hint (contDiff_dd _ (hψ _)).continuous (hasCompactSupport_dd _ (hψc _))
      hg.continuous
  have hC : Integrable fun x => (χ x * v (.inr (.inr ())) x) * g x :=
    hint (hψ _).continuous (hψc _) hg.continuous
  have e1 : (fun x => χ x * ∑ c, v c x * jetR g x c) = fun x =>
      (∑ j, ∑ i, (χ x * v (.inl j) x) * dd (dirv j i) (dd (dirv j i) g) x)
        + (∑ p : Fin n × Fin d, (χ x * v (.inr (.inl p)) x) * dd (dirv p.1 p.2) g x)
        + (χ x * v (.inr (.inr ())) x) * g x := by
    funext x
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add, mul_add, add_assoc]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [jetR, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    · congr 1
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm
      · simp [jetR, mul_assoc]
  have e2 : (fun x => jetAdj v χ x * g x) = fun x =>
      (∑ j, ∑ i, dd (dirv j i) (dd (dirv j i) fun y => χ y * v (.inl j) y) x * g x)
        - (∑ p : Fin n × Fin d, dd (dirv p.1 p.2) (fun y => χ y * v (.inr (.inl p)) y) x * g x)
        + (χ x * v (.inr (.inr ())) x) * g x := by
    funext x
    simp only [jetAdj, add_mul, sub_mul, Finset.sum_mul]
  have s1 : Integrable fun x => ∑ j, ∑ i,
      (χ x * v (.inl j) x) * dd (dirv j i) (dd (dirv j i) g) x :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hA j i
  have s2 : Integrable fun x => ∑ p : Fin n × Fin d,
      (χ x * v (.inr (.inl p)) x) * dd (dirv p.1 p.2) g x :=
    integrable_finsetSum _ fun p _ => hB p
  have t1 : Integrable fun x => ∑ j, ∑ i,
      dd (dirv j i) (dd (dirv j i) fun y => χ y * v (.inl j) y) x * g x :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hA' j i
  have t2 : Integrable fun x => ∑ p : Fin n × Fin d,
      dd (dirv p.1 p.2) (fun y => χ y * v (.inr (.inl p)) y) x * g x :=
    integrable_finsetSum _ fun p _ => hB' p
  have h1 : (∫ x, ∑ j, ∑ i, (χ x * v (.inl j) x) * dd (dirv j i) (dd (dirv j i) g) x)
      = ∫ x, ∑ j, ∑ i, dd (dirv j i) (dd (dirv j i) fun y => χ y * v (.inl j) y) x * g x := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hA j i,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hA' j i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun i _ => hA j i, integral_finsetSum _ fun i _ => hA' j i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_dd _ (hψ _) (hψc _) (contDiff_dd _ hg),
      integral_mul_dd _ (contDiff_dd _ (hψ _)) (hasCompactSupport_dd _ (hψc _)) hg, neg_neg]
  have h2 : (∫ x, ∑ p : Fin n × Fin d, (χ x * v (.inr (.inl p)) x) * dd (dirv p.1 p.2) g x)
      = -∫ x, ∑ p : Fin n × Fin d,
          dd (dirv p.1 p.2) (fun y => χ y * v (.inr (.inl p)) y) x * g x := by
    rw [integral_finsetSum _ fun p _ => hB p, integral_finsetSum _ fun p _ => hB' p,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => integral_mul_dd _ (hψ _) (hψc _) hg
  have s12 : Integrable fun x =>
      (∑ j, ∑ i, (χ x * v (.inl j) x) * dd (dirv j i) (dd (dirv j i) g) x)
        + ∑ p : Fin n × Fin d, (χ x * v (.inr (.inl p)) x) * dd (dirv p.1 p.2) g x := s1.add s2
  have t12 : Integrable fun x =>
      (∑ j, ∑ i, dd (dirv j i) (dd (dirv j i) fun y => χ y * v (.inl j) y) x * g x)
        - ∑ p : Fin n × Fin d,
          dd (dirv p.1 p.2) (fun y => χ y * v (.inr (.inl p)) y) x * g x := t1.sub t2
  rw [e1, e2, integral_add s12 hC, integral_add s1 s2, integral_add t12 hC, integral_sub t1 t2,
    h1, h2, ← sub_eq_add_neg]

end Adjoint

/-- The coordinate `(j, i)` as a complex linear form. -/
noncomputable def coordC (j : Fin n) (i : Fin d) : (Fin n → Fin d → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin d → ℝ) j))

/-- The value of the coordinate form on a coordinate direction. -/
theorem coordC_dirv (j : Fin n) (i : Fin d) (j' : Fin n) (i' : Fin d) :
    coordC j i (dirv j' i') = if j = j' ∧ i = i' then 1 else 0 := by
  have h : coordC j i (dirv j' i') = ((dirv j' i' j i : ℝ) : ℂ) := rfl
  rw [h, dirv]
  by_cases hj : j = j'
  · subst hj
    rw [Pi.single_eq_same]
    by_cases hi : i = i'
    · subst hi
      simp
    · simp [hi]
  · simp [hj]

/-- A row vector annihilating the jets of all smooth functions against every test function
vanishes: test with `1`, the coordinates and half their squares. -/
theorem eq_zero_of_annihilates_jets (i₀ : Fin d) {w : JetIdx n d → ℂ} {x₀ : Fin n → Fin d → ℝ}
    (h : ∀ g : (Fin n → Fin d → ℝ) → ℂ, ContDiff ℝ ∞ g → ∑ c, w c * jetR g x₀ c = 0) :
    w = 0 := by
  have hconst : ∀ (u : Fin n → Fin d → ℝ) (a : ℂ),
      dd u (fun _ : Fin n → Fin d → ℝ => a) = fun _ => (0 : ℂ) := by
    intro u a
    funext x
    simp [dd]
  have hu : w (.inr (.inr ())) = 0 := by
    have h1 := h (fun _ => 1) contDiff_const
    simpa [Fintype.sum_sum_type, jetR, hconst] using h1
  have hgrad : ∀ j i, w (.inr (.inl (j, i))) = 0 := by
    intro j i
    set ℓ := coordC (d := d) (n := n) j i with hℓ
    have hg : ContDiff ℝ ∞ fun x => ℓ x - ℓ x₀ := ℓ.contDiff.sub contDiff_const
    have h1 : ∀ u, dd u (fun x => ℓ x - ℓ x₀) = fun _ => ℓ u := by
      intro u
      funext x
      have := (ℓ.hasFDerivAt (x := x)).sub_const (ℓ x₀)
      rw [dd, this.fderiv]
    have h2 := h _ hg
    have h3 : ∀ p : Fin n × Fin d, ℓ (dirv p.1 p.2) = if p = (j, i) then 1 else 0 := by
      intro p
      rw [hℓ, coordC_dirv]
      exact if_congr (by rw [Prod.ext_iff, eq_comm, @eq_comm _ i]) rfl rfl
    simp only [Fintype.sum_sum_type, jetR, h1, hconst, Finset.sum_const_zero, mul_zero,
      sub_self, add_zero, zero_add, h3, mul_ite, mul_one] at h2
    simpa using h2
  have hlap : ∀ j, w (.inl j) = 0 := by
    intro j
    set ℓ := coordC (d := d) (n := n) j i₀ with hℓ
    set g : (Fin n → Fin d → ℝ) → ℂ := fun x => (ℓ x - ℓ x₀) * (ℓ x - ℓ x₀) * 2⁻¹ with hgdef
    have hg : ContDiff ℝ ∞ g :=
      ((ℓ.contDiff.sub contDiff_const).mul (ℓ.contDiff.sub contDiff_const)).mul contDiff_const
    have h1 : ∀ u, dd u g = fun x => (ℓ x - ℓ x₀) * ℓ u := by
      intro u
      funext x
      have h0 := (ℓ.hasFDerivAt (x := x)).sub_const (ℓ x₀)
      have := (h0.mul h0).mul_const (2⁻¹ : ℂ)
      have h' : HasFDerivAt g ((2⁻¹ : ℂ) • ((ℓ x - ℓ x₀) • ℓ + (ℓ x - ℓ x₀) • ℓ)) x := this
      rw [dd, h'.fderiv]
      simp only [smul_apply, add_apply, smul_eq_mul]
      ring
    have h2 : ∀ u, dd u (dd u g) = fun _ => ℓ u * ℓ u := by
      intro u
      funext x
      rw [h1]
      have h0 := ((ℓ.hasFDerivAt (x := x)).sub_const (ℓ x₀)).mul_const (ℓ u)
      rw [dd, h0.fderiv]
      simp
    have h3 : ∀ j' : Fin n, (∑ i, ℓ (dirv j' i) * ℓ (dirv j' i)) = if j' = j then 1 else 0 := by
      intro j'
      by_cases hj : j' = j
      · subst hj
        rw [ite_eq_left rfl, Finset.sum_eq_single i₀]
        · simp [hℓ, coordC_dirv]
        · intro i _ hi
          simp [hℓ, coordC_dirv, Ne.symm hi]
        · simp
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hℓ, coordC_dirv, Ne.symm hj]
    have h4 := h g hg
    have h5 : g x₀ = 0 := by simp [hgdef]
    simp only [Fintype.sum_sum_type, jetR, h2, h3] at h4
    simp only [h1, h5, sub_self, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, mul_ite,
      mul_one] at h4
    simpa using h4
  funext c
  rcases c with j | ⟨j, i⟩ | u
  · exact hlap j
  · exact hgrad j i
  · exact hu

/-- A smooth row vector annihilating the jets of a total family on an open set vanishes there. -/
theorem eq_zero_of_annihilates (i₀ : Fin d) {F : ℕ → (Fin n → Fin d → ℝ) → ℂ}
    (hF : ∀ k, ContDiff ℝ ∞ (F k)) {O O' : Set (Fin n → Fin d → ℝ)} (hO' : IsOpen O')
    (hsub : O' ⊆ O)
    (htot : ∀ g : (Fin n → Fin d → ℝ) → ℂ, Continuous g → HasCompactSupport g → tsupport g ⊆ O →
      (∀ k, ∫ x, g x * F k x = 0) → g = 0)
    {v : JetIdx n d → (Fin n → Fin d → ℝ) → ℂ} (hv : ∀ c, ContDiff ℝ ∞ (v c))
    (hann : ∀ k, ∀ x ∈ O', ∑ c, v c x * jetR (F k) x c = 0) :
    ∀ x ∈ O', ∀ c, v c x = 0 := by
  have hweak : ∀ g : (Fin n → Fin d → ℝ) → ℂ, ContDiff ℝ ∞ g →
      ∀ x ∈ O', ∑ c, v c x * jetR g x c = 0 := by
    intro g hg
    set H : (Fin n → Fin d → ℝ) → ℂ := fun x => ∑ c, v c x * jetR g x c with hH
    have hHc : Continuous H :=
      continuous_finsetSum _ fun c _ => (hv c).continuous.mul (contDiff_jetR hg c).continuous
    have hae : ∀ᵐ x ∂volume, x ∈ O' → H x = 0 := by
      refine hO'.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hHc.locallyIntegrable.locallyIntegrableOn _) fun χ hχ hχc hχs => ?_
      set χc : (Fin n → Fin d → ℝ) → ℂ := fun x => (χ x : ℂ) with hχcdef
      have h1 : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ
      have h2 : HasCompactSupport χc := hχc.comp_left Complex.ofReal_zero
      have h3 : tsupport χc ⊆ O' := (tsupport_comp_subset Complex.ofReal_zero χ).trans hχs
      have hA : jetAdj v χc = 0 := by
        have h4 : tsupport (jetAdj v χc) ⊆ tsupport χc := by
          refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
          by_contra h
          exact hx (jetAdj_eq_zero_of_notMem h)
        refine htot _ (continuous_jetAdj hv h1)
          (h2.of_isClosed_subset (isClosed_tsupport _) h4) (h4.trans (h3.trans hsub)) fun k => ?_
        rw [← integral_jetAdj_mul hv h1 h2 (hF k)]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ O'
        · simp [hann k x hx]
        · have : χc x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (h3 h)
          simp [this]
      have h5 := integral_jetAdj_mul hv h1 h2 hg
      simp only [hA, Pi.zero_apply, zero_mul, integral_zero] at h5
      simpa only [Complex.real_smul] using h5
    have h6 : Set.EqOn H 0 O' := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hO' hHc.continuousOn continuousOn_const
      exact (ae_restrict_iff' hO'.measurableSet).2 hae
    exact fun x hx => h6 hx
  intro x hx c
  have h := eq_zero_of_annihilates_jets i₀ (w := fun c => v c x) (x₀ := x)
    fun g hg => hweak g hg x hx
  exact congrFun h c

end NYMomentum.D

end
