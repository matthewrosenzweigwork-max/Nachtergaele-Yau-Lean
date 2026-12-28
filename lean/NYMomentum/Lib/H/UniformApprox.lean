module

public import NYMomentum.Lib.H.TrigFn

/-!
# The uniform approximation (tex 1190-1204)

On the scale `σ = e^{-aM}` the approximate equation in Fourier space becomes a uniform one: the
trigonometric polynomial `F` is `V_σ` times the cut wave function, up to `O(e^{-c'M})`, where
`V_σ` is the average of the pair potential.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- Polynomials are bounded by exponentials. -/
theorem exists_pow_le_exp (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 0 ≤ M → (1 + M) ^ k ≤ C * Real.exp (δ * M) := by
  refine ⟨δ⁻¹ ^ k * (k.factorial * Real.exp δ), by positivity, fun M hM => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (δ * (1 + M)) (by positivity) k
  rw [div_le_iff₀ (by positivity)] at h1
  calc (1 + M) ^ k = δ⁻¹ ^ k * (δ * (1 + M)) ^ k := by
        rw [← mul_pow, inv_mul_cancel_left₀ hδ.ne']
    _ ≤ δ⁻¹ ^ k * (Real.exp (δ * (1 + M)) * k.factorial) := by gcongr
    _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring

theorem norm_coeff_le (u : L2 d L n) (K : Fin n → Mode d) : ‖coeff u K‖ ≤ ‖u‖ := by
  have h := (C.hasSum_norm_coeff_sq u)
  have h1 := h.summable.le_tsum K fun _ _ => sq_nonneg _
  rw [h.tsum_eq] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The average of the pair potential. -/
@[expose] noncomputable def avgPot (W : Interaction d R) (σ : ℝ) (X : Config d L n) : ℝ :=
  ∫ s : Cube n d, pairPotential W (X - D.cover d L n (sh σ s))

/-- The uniform approximation at a fixed scale. -/
theorem norm_trg_sub_le (W : Interaction d R) {Cav P : ℝ}
    (hCav : ∀ (σ e : ℝ), 0 < σ → σ ≤ 1 → 0 ≤ e → ∀ (g : Config d L n → ℂ), Continuous g →
      ∀ G : L2 d L n, (G : Config d L n → ℂ) =ᵐ[volume] g →
      (∀ K, ‖coeff G K‖ ≤ e * (1 + kin L K)) →
      ∀ X, ‖avg σ g X‖ ≤ Cav * e * σ⁻¹ ^ (4 * (n * d)))
    (hP : ∀ X : Config d L n, |pairPotential W X| ≤ P) {M σ e : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (he : 0 ≤ e) {F u : L2 d L n} (hF : ∀ K ∉ modeSet L n M, coeff F K = 0)
    (hu : ∀ K ∉ modeSet L n M, coeff u K = 0)
    (h : ∀ K, ‖coeff (F - A.mulPot W 1 u) K‖ ≤ e * (1 + kin L K)) (X : Config d L n) :
    ‖trg M F X - (avgPot W σ X : ℂ) * trg M u X‖ ≤
      Cav * e * σ⁻¹ ^ (4 * (n * d)) + (csum M F + P * csum M u) * (n * d * (M * (4 * σ))) := by
  have hV := A.continuous_pairPotential (L := L) (n := n) W
  have hVc : Continuous fun X : Config d L n => (pairPotential W X : ℂ) :=
    Complex.continuous_ofReal.comp hV
  have hg : Continuous fun X : Config d L n => trg M F X - (pairPotential W X : ℂ) * trg M u X :=
    (continuous_trg M F).sub (hVc.mul (continuous_trg M u))
  have hG : ((F - A.mulPot W 1 u : L2 d L n) : Config d L n → ℂ) =ᵐ[volume]
      fun X => trg M F X - (pairPotential W X : ℂ) * trg M u X := by
    filter_upwards [Lp.coeFn_sub F (A.mulPot W 1 u), A.coeFn_mulPot W 1 u, ae_eq_trg hF,
      ae_eq_trg hu] with X h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, one_mul]
  have h1 := hCav σ e hσ hσ1 he _ hg _ hG h X
  have hs (j : Fin n) (i : Fin d) (s : Cube n d) := abs_sh_le hσ.le s j i
  have hsh : Continuous fun s : Cube n d => X - D.cover d L n (sh σ s) :=
    continuous_const.sub (D.continuous_cover.comp (continuous_sh σ))
  have hint {f : Cube n d → ℂ} (hf : Continuous f) : Integrable f volume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i1 : Integrable (fun s : Cube n d => trg M F (X - D.cover d L n (sh σ s))) volume :=
    hint ((continuous_trg M F).comp hsh)
  have i2 : Integrable (fun s : Cube n d => (pairPotential W (X - D.cover d L n (sh σ s)) : ℂ) *
      trg M u (X - D.cover d L n (sh σ s))) volume := hint ((hVc.comp hsh).mul ((continuous_trg M u).comp hsh))
  have i3 : Integrable (fun s : Cube n d => (pairPotential W (X - D.cover d L n (sh σ s)) : ℂ))
      volume := hint (hVc.comp hsh)
  have e1 : avg σ (fun X => trg M F X - (pairPotential W X : ℂ) * trg M u X) X =
      (∫ s : Cube n d, trg M F (X - D.cover d L n (sh σ s))) -
        ∫ s : Cube n d, (pairPotential W (X - D.cover d L n (sh σ s)) : ℂ) *
          trg M u (X - D.cover d L n (sh σ s)) := integral_sub i1 i2
  have e2 : (∫ s : Cube n d, trg M F (X - D.cover d L n (sh σ s))) - trg M F X =
      ∫ s : Cube n d, (trg M F (X - D.cover d L n (sh σ s)) - trg M F X) := by
    rw [integral_sub i1 (integrable_const _)]; simp
  have e3 : (∫ s : Cube n d, (pairPotential W (X - D.cover d L n (sh σ s)) : ℂ) *
          trg M u (X - D.cover d L n (sh σ s))) - (avgPot W σ X : ℂ) * trg M u X =
      ∫ s : Cube n d, (pairPotential W (X - D.cover d L n (sh σ s)) : ℂ) *
        (trg M u (X - D.cover d L n (sh σ s)) - trg M u X) := by
    rw [avgPot, ← integral_complex_ofReal, ← integral_mul_const,
      ← integral_sub i2 (i3.mul_const _)]
    simp only [mul_sub]
  have b2 : ‖(∫ s : Cube n d, trg M F (X - D.cover d L n (sh σ s))) - trg M F X‖ ≤
      csum M F * (n * d * (M * (4 * σ))) := by
    rw [e2]
    have := norm_integral_le_of_norm_le_const (μ := (volume : Measure (Cube n d)))
      (Eventually.of_forall fun s => norm_trg_shift_le hM F X (sh σ s) fun j i => hs j i s)
    simpa using this
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP X)
  have b3 : ‖(∫ s : Cube n d, (pairPotential W (X - D.cover d L n (sh σ s)) : ℂ) *
          trg M u (X - D.cover d L n (sh σ s))) - (avgPot W σ X : ℂ) * trg M u X‖ ≤
      P * (csum M u * (n * d * (M * (4 * σ)))) := by
    rw [e3]
    have := norm_integral_le_of_norm_le_const (μ := (volume : Measure (Cube n d)))
      (f := fun s : Cube n d => (pairPotential W (X - D.cover d L n (sh σ s)) : ℂ) *
        (trg M u (X - D.cover d L n (sh σ s)) - trg M u X))
      (C := P * (csum M u * (n * d * (M * (4 * σ))))) (Eventually.of_forall fun s => by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hP _) (norm_trg_shift_le hM u X (sh σ s) fun j i => hs j i s)
          (norm_nonneg _) hP0)
    simpa using this
  have e4 : trg M F X - (avgPot W σ X : ℂ) * trg M u X =
      avg σ (fun X => trg M F X - (pairPotential W X : ℂ) * trg M u X) X
      - ((∫ s : Cube n d, trg M F (X - D.cover d L n (sh σ s))) - trg M F X)
      + ((∫ s : Cube n d, (pairPotential W (X - D.cover d L n (sh σ s)) : ℂ) *
          trg M u (X - D.cover d L n (sh σ s))) - (avgPot W σ X : ℂ) * trg M u X) := by
    rw [e1]; ring
  rw [e4]
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le (avg σ (fun X => trg M F X - (pairPotential W X : ℂ) * trg M u X) X)
    ((∫ s : Cube n d, trg M F (X - D.cover d L n (sh σ s))) - trg M F X)
  linarith

theorem exists_abs_pairPotential_le (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ X : Config d L n, |pairPotential W X| ≤ P := by
  obtain ⟨P, hP⟩ := isCompact_univ.exists_bound_of_continuousOn
    (A.continuous_pairPotential (L := L) (n := n) W).continuousOn
  exact ⟨P, (norm_nonneg _).trans (hP 0 (Set.mem_univ _)), fun X => hP X (Set.mem_univ X)⟩

/-- The coefficient sum of a function of norm at most `b`. -/
theorem csum_le_of_norm_le {M b : ℝ} (hM : 0 ≤ M) {u : L2 d L n} (hb : ‖u‖ ≤ b) :
    csum M u ≤ pwc d L n * (L + 1) ^ (n * d) * b * (1 + M) ^ (n * d) := by
  refine (csum_le hM (fun K _ => (norm_coeff_le u K).trans hb) ((norm_nonneg _).trans hb)).trans
    (le_of_eq ?_)
  rw [mul_pow]; ring

/-- The size of the error in Fourier space. -/
theorem eps_le {C₀ c η M h : ℝ} (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hη' : η ≤ 1 / 4)
    (hM : 0 ≤ M) (h1 : Real.exp (-c * M / 2) ≤ |h|) (h2 : |h| ≤ Real.exp (-η * c * M)) :
    (2 * Real.exp (-c * M) / |h| + |h| * (C₀ * (1 + M ^ 2))) * C₀ ≤
      (2 + C₀) * C₀ * (1 + M) ^ 2 * Real.exp (-η * c * M) := by
  have hh0 : 0 < |h| := (Real.exp_pos _).trans_le h1
  have b1 : Real.exp (-c * M) / |h| ≤ Real.exp (-η * c * M) := by
    rw [div_le_iff₀ hh0]
    calc Real.exp (-c * M) = Real.exp (-c * M / 2) * Real.exp (-c * M / 2) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-η * c * M) * |h| := by
          refine mul_le_mul (Real.exp_le_exp.2 ?_) h1 (Real.exp_pos _).le (Real.exp_pos _).le
          nlinarith [mul_nonneg hc.le hM]
  have b2 : (1 + M ^ 2) ≤ (1 + M) ^ 2 := by nlinarith
  have b3 : (1 : ℝ) ≤ (1 + M) ^ 2 := by nlinarith
  generalize Real.exp (-η * c * M) = x at *
  have hx : 0 ≤ x := hh0.le.trans h2
  calc _ ≤ (2 * x + x * (C₀ * (1 + M) ^ 2)) * C₀ := by
        rw [mul_div_assoc]
        gcongr
    _ ≤ (2 * (x * (1 + M) ^ 2) + x * (C₀ * (1 + M) ^ 2)) * C₀ := by
        gcongr
        exact le_mul_of_one_le_right hx b3
    _ = _ := by ring

/-- The coefficient sum of the right side is polynomially bounded. -/
theorem csum_right_le (T : L2 d L n →L[ℂ] L2 d L n) {M e C₁ : ℝ} (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁)
    (he : e ≤ C₁ * (1 + M) ^ 2) {F u : L2 d L n} (hu : ‖u‖ ≤ 1)
    (h : ∀ K, ‖coeff (F - T u) K‖ ≤ e * (1 + kin L K)) :
    csum M F ≤ pwc d L n * (L + 1) ^ (n * d) * (‖T‖ + C₁ * (1 + n)) * (1 + M) ^ (n * d + 4) := by
  have hM1 : 1 ≤ 1 + M := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb : ∀ K ∈ modeSet L n M, ‖coeff F K‖ ≤ (‖T‖ + C₁ * (1 + n)) * (1 + M) ^ 4 := by
    intro K hK
    have hk0 := kin_nonneg (L := L) K
    have e1 : coeff F K = coeff (F - T u) K + coeff (T u) K := by
      rw [← A.coeff_add, sub_add_cancel]
    have e2 : ‖coeff (T u) K‖ ≤ ‖T‖ := by
      refine (norm_coeff_le _ K).trans ((T.le_opNorm _).trans ?_)
      exact mul_le_of_le_one_right (norm_nonneg _) hu
    have h5 : 1 + kin L K ≤ (1 + n) * (1 + M) ^ 2 := by
      have h6 := kin_le_of_mem hK
      nlinarith [mul_nonneg hn0 hM]
    have e3 : e * (1 + kin L K) ≤ C₁ * (1 + n) * (1 + M) ^ 4 := by
      calc e * (1 + kin L K) ≤ (C₁ * (1 + M) ^ 2) * ((1 + n) * (1 + M) ^ 2) :=
            mul_le_mul he h5 (by linarith) (by positivity)
        _ = _ := by ring
    have h7 : ‖T‖ ≤ ‖T‖ * (1 + M) ^ 4 := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hM1)
    rw [e1, add_mul]
    exact (norm_add_le _ _).trans (by linarith [h K])
  refine (csum_le hM hb (by positivity)).trans (le_of_eq ?_)
  rw [mul_pow, pow_add]; ring

/-- Loss of the averaging. -/
theorem exp_loss {a b M : ℝ} (N : ℕ) (hab : (N : ℝ) * a + a ≤ b) (hM : 0 ≤ M) :
    Real.exp (-b * M) * (Real.exp (-a * M))⁻¹ ^ N ≤ Real.exp (-a * M) := by
  rw [← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_right hab hM]

/-- Collection of the two errors. -/
theorem collect {Cav C₁ C₂ C₃ E a b M y z e x P m : ℝ} {N k : ℕ} (hCav : 0 ≤ Cav) (hC₁ : 0 ≤ C₁)
    (hm : 0 ≤ m) (hP : 0 ≤ P) (hM : 0 ≤ M) (hx : 0 < x) (he : e = C₁ * (1 + M) ^ 2 * b)
    (hb : b * x⁻¹ ^ N ≤ x) (hy : y ≤ C₂ * (1 + M) ^ k) (hz : z ≤ C₃ * (1 + M) ^ k)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hk : 1 ≤ k)
    (hE : (1 + M) ^ (k + 1) * x ≤ E * Real.exp (-a * M)) :
    Cav * e * x⁻¹ ^ N + (y + P * z) * (m * (M * (4 * x))) ≤
      (Cav * C₁ + (C₂ + P * C₃) * (4 * m)) * E * Real.exp (-a * M) := by
  have hM1 : 1 ≤ 1 + M := by linarith
  have h6 : (1 + M) ^ 2 ≤ (1 + M) ^ (k + 1) := pow_le_pow_right₀ hM1 (by omega)
  have t1 : Cav * e * x⁻¹ ^ N ≤ Cav * C₁ * ((1 + M) ^ (k + 1) * x) := by
    calc _ = Cav * C₁ * ((1 + M) ^ 2 * (b * x⁻¹ ^ N)) := by rw [he]; ring
      _ ≤ Cav * C₁ * ((1 + M) ^ 2 * x) := by gcongr
      _ ≤ _ := by gcongr
  have t2 : (y + P * z) * (m * (M * (4 * x))) ≤
      (C₂ + P * C₃) * (4 * m) * ((1 + M) ^ (k + 1) * x) := by
    calc _ ≤ (C₂ * (1 + M) ^ k + P * (C₃ * (1 + M) ^ k)) * (m * ((1 + M) * (4 * x))) := by
          gcongr
          linarith
      _ = _ := by rw [pow_succ]; ring
  calc _ ≤ (Cav * C₁ + (C₂ + P * C₃) * (4 * m)) * ((1 + M) ^ (k + 1) * x) := by linarith
    _ ≤ (Cav * C₁ + (C₂ + P * C₃) * (4 * m)) * (E * Real.exp (-a * M)) := by gcongr
    _ = _ := by ring

/-- (tex 1190-1204) The uniform form of the approximate equation. -/
theorem exists_uniform (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (n : ℕ) {c η : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ C a c' : ℝ, ∃ k : ℕ, 0 ≤ C ∧ 0 < a ∧ 0 < c' ∧ ∀ ψ : sector d L n, ‖ψ‖ = 1 → ∀ t h M : ℝ,
      0 ≤ M → Real.exp (-c * M / 2) ≤ |h| → |h| ≤ Real.exp (-η * c * M) →
      ‖sectorPropagator W n t ψ - cut M (sectorPropagator W n t ψ)‖ ≤ Real.exp (-c * M) →
      ‖sectorPropagator W n (t + h) ψ - cut M (sectorPropagator W n (t + h) ψ)‖ ≤
        Real.exp (-c * M) →
      ∃ F : L2 d L n, csum M F ≤ C * (1 + M) ^ k ∧ ∀ X,
        ‖trg M F X - (avgPot W (Real.exp (-a * M)) X : ℂ) *
          trg M (cut M (sectorPropagator W n t ψ) : L2 d L n) X‖ ≤ C * Real.exp (-c' * M) := by
  have hL : 0 < L := Fact.out
  obtain ⟨C₀, hC₀, hap⟩ := exists_approx W L n
  obtain ⟨Cav, hCav0, hCav⟩ := exists_avg_bound d L n
  obtain ⟨P, hP0, hP⟩ := exists_abs_pairPotential_le W L n
  obtain ⟨a, ha0, ha1⟩ : ∃ a : ℝ, 0 < a ∧ ((4 * (n * d) : ℕ) : ℝ) * a + a ≤ η * c := by
    refine ⟨η * c / (((4 * (n * d) : ℕ) : ℝ) + 1), by positivity, le_of_eq ?_⟩
    field_simp
  have hq0 : 0 ≤ pwc d L n * (L + 1) ^ (n * d) := mul_nonneg pwc_pos.le (by positivity)
  have hC₁0 : 0 ≤ (2 + C₀) * C₀ := by positivity
  obtain ⟨E, hE0, hE⟩ := exists_pow_le_exp (n * d + 4 + 1) (half_pos ha0)
  set q := pwc d L n * (L + 1) ^ (n * d) with hq
  set C₁ := (2 + C₀) * C₀ with hC₁
  set C₂ := q * (‖(A.mulPot W 1 : L2 d L n →L[ℂ] L2 d L n)‖ + C₁ * (1 + n)) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set C₅ := (Cav * C₁ + (C₂ + P * q) * (4 * (n * d))) * E with hC₅
  have hC₅0 : 0 ≤ C₅ := by positivity
  refine ⟨C₂ + C₅, a, a / 2, n * d + 4, by positivity, ha0, half_pos ha0,
    fun ψ hψ t h M hM h1 h2 h3 h4 => ?_⟩
  have hh : h ≠ 0 := by
    rintro rfl
    rw [abs_zero] at h1
    exact absurd h1 (not_le.2 (Real.exp_pos _))
  obtain ⟨F, hF, hFa⟩ := hap ψ hψ t h M _ hh h3 h4
  have hun : ‖(cut M (sectorPropagator W n t ψ) : L2 d L n)‖ ≤ 1 := by
    refine (norm_cut_le (sectorPropagator W n t ψ) M).trans ?_
    rw [norm_sectorPropagator, hψ]
  have hucut : ∀ K ∉ modeSet L n M,
      coeff (cut M (sectorPropagator W n t ψ) : L2 d L n) K = 0 := fun K hK =>
    coeff_cut_of_notMem _ hK
  generalize (cut M (sectorPropagator W n t ψ) : L2 d L n) = u at *
  have heps := eps_le (C₀ := C₀) (by linarith) hc hη' hM h1 h2
  rw [← hC₁] at heps
  have hM1 : 1 ≤ 1 + M := by linarith
  have hexp1 : Real.exp (-η * c * M) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg (mul_nonneg hη.le hc.le) hM]
  have hFa' : ∀ K, ‖coeff (F - A.mulPot W 1 u) K‖ ≤
      (C₁ * (1 + M) ^ 2 * Real.exp (-η * c * M)) * (1 + kin L K) := fun K => by
    refine (hFa K).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right heps (by linarith [kin_nonneg (L := L) K])
  have hcF : csum M F ≤ C₂ * (1 + M) ^ (n * d + 4) :=
    csum_right_le (A.mulPot W 1) hM hC₁0 (mul_le_of_le_one_right (by positivity) hexp1) hun hFa'
  have hcu : csum M u ≤ q * (1 + M) ^ (n * d + 4) := by
    refine (csum_le_of_norm_le hM hun).trans ?_
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (by omega)) hq0
  refine ⟨F, hcF.trans ?_, fun X => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hσ1 : Real.exp (-a * M) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg ha0.le hM]
  refine (norm_trg_sub_le W hCav hP hM (Real.exp_pos (-a * M)) hσ1 (by positivity) hF hucut
    hFa' X).trans ?_
  have hl := exp_loss (4 * (n * d)) ha1 hM
  rw [← neg_mul] at hl
  have t3 : (1 + M) ^ (n * d + 4 + 1) * Real.exp (-a * M) ≤ E * Real.exp (-(a / 2) * M) := by
    calc _ ≤ E * Real.exp (a / 2 * M) * Real.exp (-a * M) :=
          mul_le_mul_of_nonneg_right (hE M hM) (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  refine (collect hCav0 hC₁0 (by positivity) hP0 hM (Real.exp_pos _) rfl hl hcF hcu hC₂0 hq0
    (by omega) t3).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end NYMomentum.H

end
