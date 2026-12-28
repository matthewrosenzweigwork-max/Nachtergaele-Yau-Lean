module

public import NYMomentum.Lib.G.MainII
public import NYMomentum.Lib.I.Evolve
public import NYMomentum.Lib.I.FreeJets
public import NYMomentum.Lib.I.FreeLimit
public import NYMomentum.Lib.I.NullZeros

/-!
# `p:free`(ii), rigidity (tex 2598-2632)

If one exponential moment of the free local Gibbs state is finite, all eigenfunctions of `K_1` are real
analytic; hence a multiplier which is constant on an open set is constant.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {βs : ℝ}

/-- An eigenvector of `γ` bounds the occupation numbers from below. -/
theorem le_N_of_eigenvector {Γ : DensityMatrix d L} {γ : B.H1 d L →L[ℂ] B.H1 d L}
    (hγ : IsOneParticle Γ γ) {v : B.H1 d L} (hv : ‖v‖ = 1) {F : ℝ} (h : γ v = (F : ℂ) • v)
    (k : Mode d) : F * ‖⟪pw L k, v⟫_ℂ‖ ^ 2 ≤ Γ.N k := by
  have hp := oneParticle_isPositive hγ
  set c := ⟪v, pw L k⟫_ℂ with hc
  have hc' : ⟪pw L k, v⟫_ℂ = conj c := (inner_conj_symm _ _).symm
  have h1 : 0 ≤ (⟪pw L k - c • v, γ (pw L k - c • v)⟫_ℂ).re := hp.re_inner_nonneg_right _
  have h2 : ⟪v, γ (pw L k)⟫_ℂ = F * c := by
    refine (hp.isSymmetric v (pw L k)).symm.trans ?_
    change ⟪γ v, pw L k⟫_ℂ = _
    rw [h, inner_smul_left, Complex.conj_ofReal]
  have h3 : ⟪pw L k - c • v, γ (pw L k - c • v)⟫_ℂ =
      ⟪pw L k, γ (pw L k)⟫_ℂ - ((F * ‖c‖ ^ 2 : ℝ) : ℂ) := by
    have h4 : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
    rw [map_sub, map_smul, h, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      h2, hc', h4]
    have h5 : ((‖c‖ ^ 2 : ℝ) : ℂ) = conj c * c := by
      rw [Complex.conj_mul']; norm_cast
    rw [Complex.ofReal_mul, h5]
    ring
  rw [h3, Complex.sub_re, Complex.ofReal_re, ← N_eq_re_inner hγ] at h1
  rw [hc', RCLike.norm_conj]
  linarith

/-- All eigenfunctions of the one-particle operator are real analytic. -/
theorem exists_analytic_basis (hd : 1 ≤ d) (hβ : 0 < βs) (m : Multipliers d L βs)
    {Γ : DensityMatrix d L} (hΓ : IsLocalGibbs hβ (freeInteraction d) m Γ) {a : ℝ} (ha : 0 < a)
    (hM : Γ.M a < ∞) :
    ∃ (b : HilbertBasis ℕ ℂ (sector d L 1)) (lam : ℕ → ℝ) (f : ℕ → Config d L 1 → ℂ),
      (∀ k, (b k, (lam k : ℂ) • b k) ∈ (localK (freeInteraction d) m 1).graph) ∧
      (∀ k, IsAnalytic (f k)) ∧
      ∀ k, ((b k : L2 d L 1) : Config d L 1 → ℂ) =ᵐ[volume] f k := by
  obtain ⟨b, lam, hb⟩ := G.exists_eigenbasis_localK hβ (freeInteraction d) hd le_rfl m
  obtain ⟨γ, hγ⟩ := exists_oneParticle Γ
  have hL : 0 < L := Fact.out
  have hg (k : ℕ) : (b k, (lam k : ℂ) • b k) ∈ (localK (freeInteraction d) m 1).graph := by
    obtain ⟨hk, e⟩ := hb k
    rw [← e]
    exact LinearPMap.mem_graph _ ⟨b k, hk⟩
  have key (k : ℕ) : expNormSq a (b k : L2 d L 1) ≠ ∞ := by
    set F : ℝ := 1 / (1 + Real.exp (lam k)) with hF
    have hF0 : 0 < F := by positivity
    have hev : γ (oneV (b k : L2 d L 1)) = (F : ℂ) • oneV (b k : L2 d L 1) :=
      oneParticle_eigenvector hβ m hΓ hγ (by rw [← graph_localK hβ]; exact hg k)
    have hv : ‖oneV (b k : L2 d L 1)‖ = 1 := by
      have h1 := inner_oneV (b k : L2 d L 1) (b k : L2 d L 1)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      have h2 : ‖(b k : L2 d L 1)‖ = 1 := b.orthonormal.1 k
      rw [h2] at h1
      rw [RCLike.ofReal_one, one_pow] at h1
      have h3 : ‖oneV (b k : L2 d L 1)‖ ^ 2 = 1 := Complex.ofReal_injective (by
        rw [Complex.ofReal_pow, Complex.ofReal_one]; exact h1)
      nlinarith [norm_nonneg (oneV (b k : L2 d L 1))]
    have hS : ∑' q : Mode d, ENNReal.ofReal (Real.exp (a * ‖momentum L q‖) * Γ.N q) ≠ ∞ := by
      intro h
      rw [DensityMatrix.M, h, ENNReal.mul_top (by simp; positivity)] at hM
      exact lt_irrefl _ hM
    have h1 : expNormSq a (b k : L2 d L 1) ≤ ENNReal.ofReal F⁻¹ *
        ∑' q : Mode d, ENNReal.ofReal (Real.exp (a * ‖momentum L q‖) * Γ.N q) := by
      rw [expNormSq, ← ENNReal.tsum_mul_left,
        ← (Equiv.funUnique (Fin 1) (Mode d)).symm.tsum_eq]
      refine _root_.tsum_le_tsum fun q => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := le_N_of_eigenvector hγ hv hev q
      rw [inner_pw_oneV] at h2
      have h3 : (Equiv.funUnique (Fin 1) (Mode d)).symm q = fun _ => q := rfl
      rw [h3, Finset.univ_unique, Finset.sum_singleton]
      calc Real.exp (a * ‖momentum L q‖) * ‖coeff (b k : L2 d L 1) fun _ => q‖ ^ 2
          = F⁻¹ * (Real.exp (a * ‖momentum L q‖) *
            (F * ‖coeff (b k : L2 d L 1) fun _ => q‖ ^ 2)) := by field_simp
        _ ≤ _ := by gcongr
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS) h1
  choose f hf hbf using fun k => G.exists_isAnalytic_of_expNormSq le_rfl ha (key k)
  exact ⟨b, lam, f, hg, hf, hbf⟩

/-- **Analytic products of the multipliers.** -/
theorem exists_products (hd : 1 ≤ d) (hβ : 0 < βs) (m : Multipliers d L βs)
    {Γ : DensityMatrix d L} (hΓ : IsLocalGibbs hβ (freeInteraction d) m Γ) {a : ℝ} (ha : 0 < a)
    (hM : Γ.M a < ∞) :
    ∃ (E Fβ Fζ : Config d L 1 → ℂ) (Fξ : Fin d → Config d L 1 → ℂ), IsAnalytic E ∧ E ≠ 0 ∧
      IsAnalytic Fβ ∧ IsAnalytic Fζ ∧ (∀ i, IsAnalytic (Fξ i)) ∧
      (∀ᵐ X : Config d L 1, (m.β (X 0) : ℂ) * E X = Fβ X) ∧
      (∀ᵐ X : Config d L 1, (m.ζ (X 0) : ℂ) * E X = Fζ X) ∧
      ∀ i, ∀ᵐ X : Config d L 1, ((m.ξ (X 0)).ofLp i : ℂ) * E X = Fξ i X := by
  obtain ⟨b, lam, f, hg, hf, hbf⟩ := exists_analytic_basis hd hβ m hΓ ha hM
  obtain ⟨k, x, hx⟩ := D.exists_det_jet_ne_zero hd b f hf hbf
  exact exists_products_of_equations m (fun r => hf (k r)) (lam := fun r => (lam (k r) : ℂ))
    (fun r p hp => G.integral_biDens hβ _ m (hg (k r)) (G.an_mem_test (hf _)) (hbf _) hp) hx

/-- A function on the torus with an analytic product is constant if it is constant on an open set. -/
theorem const_of_product {g : Torus d 1 → ℝ} (hg : Measurable g) {E F : Config d L 1 → ℂ}
    (hE : IsAnalytic E) (hE0 : E ≠ 0) (hF : IsAnalytic F)
    (h : ∀ᵐ X : Config d L 1, (g (C.scaleMap d L (X 0)) : ℂ) * E X = F X) {U : Set (Torus d 1)}
    (hU : IsOpen U) (hne : U.Nonempty) {z : ℝ} (hz : ∀ᵐ x ∂volume.restrict U, g x = z) :
    ∀ᵐ x, g x = z := by
  have hL : 0 < L := Fact.out
  have hcont : Continuous fun X : Config d L 1 => C.scaleMap d L (X 0) :=
    C.continuous_scaleMap.comp (continuous_apply 0)
  have hdiag := measurePreserving_diag (d := d) (L := L)
  have hsurj : Function.Surjective fun X : Config d L 1 => C.scaleMap d L (X 0) := fun y => by
    obtain ⟨x, hx⟩ := C.surjective_scaleMap (d := d) (L := L) y
    exact ⟨fun _ => x, hx⟩
  have hq : QuasiMeasurePreserving (fun X : Config d L 1 => X 0) volume volume :=
    Measure.quasiMeasurePreserving_eval (fun _ : Fin 1 => (volume : Measure (Torus d L))) 0
  have hq' := C.quasiMeasurePreserving_scaleMap.comp hq
  rw [ae_restrict_iff' hU.measurableSet] at hz
  have h1 := hq'.ae hz
  have hFE : IsAnalytic (F - (z : ℂ) • E) := G.an_sub hF (G.an_const_smul hE _)
  have h2 : F - (z : ℂ) • E = 0 := by
    refine G.an_eq_zero_of_isOpen hFE (hU.preimage hcont) (hne.preimage hsurj) ?_
    refine G.eq_zero_on_of_ae (G.an_continuous hFE) (hU.preimage hcont) ?_
    filter_upwards [h, h1] with X hX hX1 hXU
    have h3 : g (C.scaleMap d L (X 0)) = z := hX1 hXU
    rw [h3] at hX
    simp [← hX]
  have h3 : ∀ᵐ X : Config d L 1, g (C.scaleMap d L (X 0)) = z := by
    filter_upwards [h, an_ae_ne_zero hE hE0] with X hX hX0
    have h4 := congrFun h2 X
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← hX, ← sub_mul,
      mul_eq_zero, hX0, or_false, sub_eq_zero] at h4
    exact_mod_cast h4
  have h5 : ∀ᵐ x : Torus d L, g (C.scaleMap d L x) = z := hdiag.quasiMeasurePreserving.ae h3
  have h6 : ∀ᵐ y ∂Measure.map (C.scaleMap d L) volume, g y = z :=
    (ae_map_iff C.continuous_scaleMap.aemeasurable (hg (measurableSet_singleton z))).2 h5
  rw [map_scaleMap] at h6
  exact (Measure.absolutelyContinuous_smul (by simp; positivity)).ae_le h6

/-- **`p:free`(ii), rigidity.** -/
theorem free_rigid (hd : 1 ≤ d) (hβ : 0 < βs)
    (m : Multipliers d 1 βs) (Γ : DensityMatrix d L)
    (hΓ : IsLocalGibbs hβ (freeInteraction d) (m.scale L) Γ) {a t : ℝ} (ha : 0 < a)
    (hM : (Γ.evolve (freeInteraction d) t).M a < ∞) {U : Set (Torus d 1)} (hU : IsOpen U)
    (hne : U.Nonempty) :
    (∀ z, (∀ᵐ x ∂volume.restrict U, m.ζ x = z) → ∀ᵐ x, m.ζ x = z) ∧
    (∀ z, (∀ᵐ x ∂volume.restrict U, m.ξ x = z) → ∀ᵐ x, m.ξ x = z) ∧
    (∀ z, (∀ᵐ x ∂volume.restrict U, m.β x = z) → ∀ᵐ x, m.β x = z) := by
  rw [M_evolve_free] at hM
  obtain ⟨E, Fβ, Fζ, Fξ, hE, hE0, hFβ, hFζ, hFξ, eβ, eζ, eξ⟩ :=
    exists_products hd hβ (m.scale L) hΓ ha hM
  refine ⟨fun z hz => const_of_product m.meas.1 hE hE0 hFζ eζ hU hne hz, fun z hz => ?_,
    fun z hz => const_of_product m.meas.2.2 hE hE0 hFβ eβ hU hne hz⟩
  have hm (i : Fin d) : Measurable fun x => (m.ξ x).ofLp i :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp m.meas.2.1)
  have h1 (i : Fin d) : ∀ᵐ x, (m.ξ x).ofLp i = z.ofLp i :=
    const_of_product (hm i) hE hE0 (hFξ i) (eξ i) hU hne (hz.mono fun x hx => by rw [hx])
  filter_upwards [ae_all_iff.2 h1] with x hx
  exact PiLp.ext hx

end NYMomentum.I

end
