module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import NYMomentum.Defs.Marginal
public import NYMomentum.Lib.D.Marginal

/-!
# Integration over unused particles

For an injective map `ι : Fin n → Fin N` of particle labels, `push ι Φ` integrates a function `Φ` of
`N` particles over the particles outside the range of `ι`. This is the dual of the pullback
`u ↦ u(Y ∘ ι)` along a coordinate projection (tex 726-731).
-/

open MeasureTheory Filter Topology

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n N : ℕ}

instance instBorelConfig : BorelSpace (Config d L n) := Pi.borelSpace

instance instHaarConfig : (volume : Measure (Config d L n)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure fun _ : Fin n => (volume : Measure (Torus d L))

/-- `(X, Y) ↦` the configuration equal to `X` on the range of `ι` and to `Y` elsewhere. -/
@[expose] noncomputable def glueHom (ι : Fin n → Fin N) :
    Config d L n × Config d L N →+ Config d L N where
  toFun p := Function.extend ι p.1 p.2
  map_zero' := by
    funext k
    by_cases h : ∃ a, ι a = k <;> simp [Function.extend_def, h]
  map_add' p q := by
    funext k
    by_cases h : ∃ a, ι a = k <;> simp [Function.extend_def, h]

omit [Fact (0 < L)] in
theorem continuous_glue (ι : Fin n → Fin N) :
    Continuous fun p : Config d L n × Config d L N => Function.extend ι p.1 p.2 := by
  refine continuous_pi fun k => ?_
  by_cases h : ∃ a, ι a = k
  · simp only [Function.extend_def, h, dite_true]
    fun_prop
  · simp only [Function.extend_def, h, dite_false]
    fun_prop

/-- The volume of the configuration space. -/
theorem volume_config : (volume : Measure (Config d L n)) Set.univ = ENNReal.ofReal ((L ^ d) ^ n) := by
  have hL : 0 ≤ L := (Fact.out : 0 < L).le
  rw [← Set.pi_univ, volume_pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Set.pi_univ, volume_pi_pi]
  simp [ENNReal.ofReal_pow, hL, pow_nonneg]

/-- Gluing pushes the product measure to a multiple of the volume. -/
theorem measurePreserving_glue (ι : Fin n → Fin N) :
    MeasurePreserving (fun p : Config d L n × Config d L N => Function.extend ι p.1 p.2)
      (ENNReal.ofReal (((L ^ d) ^ n)⁻¹) • (volume.prod volume)) volume := by
  have hL : 0 < (L ^ d) ^ n := pow_pos (pow_pos (Fact.out : 0 < L) d) n
  have h0 : ENNReal.ofReal (((L ^ d) ^ n)⁻¹) ≠ 0 := by simpa using hL
  have : ((volume : Measure (Config d L n)).prod
      (volume : Measure (Config d L N))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have := Measure.IsAddHaarMeasure.smul
    ((volume : Measure (Config d L n)).prod (volume : Measure (Config d L N))) h0
    ENNReal.ofReal_ne_top
  refine AddMonoidHom.measurePreserving (f := glueHom (d := d) (L := L) ι) (continuous_glue ι)
    (fun Y => ⟨(Y ∘ ι, Y), ?_⟩) ?_
  · funext k
    change Function.extend ι (Y ∘ ι) Y k = Y k
    by_cases h : ∃ a, ι a = k
    · obtain ⟨a, rfl⟩ := h
      simp only [Function.extend_def, exists_apply_eq_apply, dite_true, Function.comp_apply]
      exact congrArg Y (Classical.choose_spec (⟨a, rfl⟩ : ∃ b, ι b = ι a))
    · simp [h]
  · rw [smul_apply, ← Set.univ_prod_univ, Measure.prod_prod, volume_config, smul_eq_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hL.le), inv_mul_cancel₀ hL.ne',
      ENNReal.ofReal_one, one_mul]

/-- The integral of `Φ` over the particles outside the range of `ι`. -/
@[expose] noncomputable def push (ι : Fin n → Fin N) (Φ : Config d L N → ℂ) (X : Config d L n) : ℂ :=
  ((((L ^ d) ^ n)⁻¹ : ℝ) : ℂ) * ∫ Y : Config d L N, Φ (Function.extend ι X Y)

/-- Fubini for the gluing map. -/
theorem integral_glue (ι : Fin n → Fin N) {g : Config d L N → ℂ} (hg : Integrable g) :
    ((((L ^ d) ^ n)⁻¹ : ℝ) : ℂ) * ∫ X : Config d L n, ∫ Y : Config d L N,
      g (Function.extend ι X Y) = ∫ Y, g Y := by
  have hL : 0 < (L ^ d) ^ n := pow_pos (pow_pos (Fact.out : 0 < L) d) n
  have hm := measurePreserving_glue (d := d) (L := L) ι
  have h0 : ENNReal.ofReal (((L ^ d) ^ n)⁻¹) ≠ 0 := by simpa using hL
  have hi : Integrable (fun p : Config d L n × Config d L N => g (Function.extend ι p.1 p.2))
      (volume.prod volume) :=
    (integrable_smul_measure h0 ENNReal.ofReal_ne_top).1 (hm.integrable_comp_of_integrable hg)
  rw [← integral_prod _ hi]
  conv_rhs => rw [← hm.map_eq]
  rw [integral_map hm.aemeasurable (hm.map_eq.symm ▸ hg.aestronglyMeasurable), integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 hL.le), Complex.real_smul]

omit [Fact (0 < L)] in
theorem glue_comp {ι : Fin n → Fin N} (hι : Function.Injective ι) (X : Config d L n)
    (Y : Config d L N) : (Function.extend ι X Y : Config d L N) ∘ ι = X :=
  funext fun a => hι.extend_apply X Y a

/-- Duality between `push ι` and the pullback along the projection `Y ↦ Y ∘ ι`. -/
theorem integral_mul_push {ι : Fin n → Fin N} (hι : Function.Injective ι) (u : Config d L n → ℂ)
    (Φ : Config d L N → ℂ) (h : Integrable fun Y : Config d L N => u (Y ∘ ι) * Φ Y) :
    ∫ X, u X * push ι Φ X = ∫ Y, u (Y ∘ ι) * Φ Y := by
  rw [← integral_glue ι h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have h1 : ∀ Y : Config d L N, u ((Function.extend ι X Y : Config d L N) ∘ ι) *
      Φ (Function.extend ι X Y) = u X * Φ (Function.extend ι X Y) := fun Y => by rw [glue_comp hι]
  simp only [push]
  rw [integral_congr_ae (Eventually.of_forall h1), integral_const_mul]
  ring

/-- Multiplication by a function of the remaining particles. -/
theorem mul_push {ι : Fin n → Fin N} (hι : Function.Injective ι) (u : Config d L n → ℂ)
    (Φ : Config d L N → ℂ) : u * push ι Φ = push ι fun Y => u (Y ∘ ι) * Φ Y := by
  funext X
  have h1 : ∀ Y : Config d L N, u ((Function.extend ι X Y : Config d L N) ∘ ι) *
      Φ (Function.extend ι X Y) = u X * Φ (Function.extend ι X Y) := fun Y => by rw [glue_comp hι]
  simp only [Pi.mul_apply, push]
  rw [integral_congr_ae (Eventually.of_forall h1), integral_const_mul]
  ring

/-- `marginal` is `push` for one particle. -/
theorem marginal_eq_push (j : Fin n) (Φ : Config d L n → ℂ) :
    marginal j Φ = push (fun _ : Fin 1 => j) Φ := by
  funext x
  simp only [marginal, push, pow_one]
  congr 2
  funext Y
  congr 1
  funext k
  by_cases h : k = j
  · subst h
    have hi : Function.Injective fun _ : Fin 1 => k := Function.injective_of_subsingleton _
    rw [Function.update_self]
    exact (hi.extend_apply x Y 0).symm
  · rw [Function.update_of_ne h, Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; exact h ha.symm)]

/-- The marginals of `push ι Φ` are marginals of `Φ`. -/
theorem marginal_push {ι : Fin n → Fin N} (hι : Function.Injective ι) (k : Fin n)
    {Φ : Config d L N → ℂ} (hΦ : Continuous Φ) :
    marginal k (push ι Φ) = marginal (ι k) Φ := by
  funext x
  have hc : Continuous fun Y : Config d L N => Φ (Function.update Y (ι k) (x 0)) :=
    hΦ.comp (continuous_id.update _ continuous_const)
  simp only [marginal, push, integral_const_mul]
  congr 1
  rw [← integral_glue ι (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun X => integral_congr_ae
    (Eventually.of_forall fun Y => ?_))
  change Φ _ = Φ _
  congr 1
  funext l
  by_cases h : ∃ a, ι a = l
  · obtain ⟨a, rfl⟩ := h
    rw [hι.extend_apply]
    by_cases ha : a = k
    · subst ha; simp
    · rw [Function.update_of_ne ha, Function.update_of_ne (hι.ne ha), hι.extend_apply]
  · rw [Function.extend_apply' _ _ _ h, Function.update_of_ne (fun hl => h ⟨k, hl.symm⟩),
      Function.extend_apply' _ _ _ h]

/-- The pushforward of a smooth function is smooth. -/
theorem push_mem_test (ι : Fin n → Fin N) {Φ : Config d L N → ℂ} (h : Φ ∈ Test d L N) :
    push ι Φ ∈ Test d L n := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift Φ) := h
  have hc : Continuous Φ := D.continuous_of_continuous_lift hs.continuous
  have hl : ∀ x : Fin n → Fin d → ℝ, lift (push ι Φ) x = ((((L ^ d) ^ n)⁻¹ : ℝ) : ℂ) *
      ∫ y in D.box d L N, lift Φ (Function.extend ι x y) := by
    intro x
    have hc' : Continuous fun Y : Config d L N => Φ (Function.extend ι (D.cover d L n x) Y) :=
      hc.comp ((continuous_glue (d := d) (L := L) ι).comp
        (Continuous.prodMk_right (D.cover d L n x)))
    change _ * ∫ Y, Φ (Function.extend ι (D.cover d L n x) Y) = _
    rw [D.integral_eq_setIntegral_box hc']
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    change Φ _ = Φ _
    congr 1
    funext k i
    by_cases hk : ∃ a, ι a = k <;> simp [Function.extend_def, hk, D.cover]
  change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift (push ι Φ))
  rw [funext hl]
  refine contDiff_const.mul ?_
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (Fin n → Fin d → ℝ) × (Fin N → Fin d → ℝ) => lift Φ (Function.extend ι p.1 p.2)) := by
    refine hs.comp (contDiff_pi.2 fun k => ?_)
    by_cases hk : ∃ a, ι a = k
    · simp only [Function.extend_def, hk, dite_true]
      exact (contDiff_apply ℝ (fun _ : Fin n => Fin d → ℝ) _).comp contDiff_fst
    · simp only [Function.extend_def, hk, dite_false]
      exact (contDiff_apply ℝ (fun _ : Fin N => Fin d → ℝ) k).comp contDiff_snd
  exact contDiffOn_univ.1 (convex_univ.contDiffOn_setIntegral_of_contDiffOn (W := Set.univ)
    uniqueDiffOn_univ uniqueDiffOn_univ hF.contDiffOn (D.isCompact_box d L N)
    (D.isCompact_box d L N).measure_lt_top.ne (Set.subset_univ _))

end NYMomentum.G

end
