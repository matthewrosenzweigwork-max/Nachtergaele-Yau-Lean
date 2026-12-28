module

public import NYMomentum.Frozen.CurrentError
public import NYMomentum.Frozen.CutoffWeight
public import NYMomentum.Frozen.CutoffWeightFixed
public import NYSupplement.Lib.Fails

/-!
# The theorems of the paper for the cutoff of NY

`cutoff_weight`, `cutoff_weight_fixed` and `current_error` are used as they stand; their hypothesis on `φ` is supplied by `bound_eventually`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Convolution

public section

namespace NYSupplement

open NYMomentum

variable {d : ℕ}

/-- `φ̂_M` for `M ≥ M₀`, and `0` below: a family to which the theorems of the paper apply. -/
theorem exists_family {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) :
    ∃ φ : ℝ → Space d → ℂ, (∀ M p, 2 * M ≤ ‖p‖ → ‖φ M p‖ ≤ Real.exp (-M ^ 2)) ∧
      ∀ᶠ M in atTop, φ M = ft (nyCutoff g (scaled χ M) M) := by
  classical
  obtain ⟨M₀, -, h⟩ := bound_eventually hg hχ
  refine ⟨fun M => if M₀ ≤ M then ft (nyCutoff g (scaled χ M) M) else 0, fun M p hp => ?_, ?_⟩
  · by_cases hM : M₀ ≤ M
    · simp only [ite_eq_left hM]; exact (h M hM).2 p hp
    · simp only [ite_eq_right hM, Pi.zero_apply, norm_zero]; exact (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop M₀] with M hM using ite_eq_left hM

theorem weight {R : ℝ} (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0)
    (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ)
    (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j) (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j))
    (s : ℕ → ℕ) (hs : StrictMono s) (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (hw : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p
      ∂(Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j))) atTop (𝓝 (∫ p, f p ∂ν)))
    {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (‖1 - ft (nyCutoff g (scaled χ M) M) p‖ * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) ∧
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (|1 - ‖ft (nyCutoff g (scaled χ M) M) p‖ ^ 2| * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) := by
  obtain ⟨φ, h1, h2⟩ := exists_family hg hχ
  obtain ⟨h3, h4⟩ := cutoff_weight Ls hd W hW hL Γ t₀ τ hτ h s hs ν hw φ h1 j hb
  exact ⟨h3.congr' (h2.mono fun M hM => by rw [hM]), h4.congr' (h2.mono fun M hM => by rw [hM])⟩

theorem weight_fixed {R L : ℝ} [Fact (0 < L)] (W : Interaction d R) (Γ : DensityMatrix d L)
    (t : ℝ) (ht : ∀ b > 0, Tendsto (fun M : ℝ =>
      ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop (𝓝 ∞))
    {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (‖1 - ft (nyCutoff g (scaled χ M) M) p‖ * ‖p‖ ^ j) ∂(Γ.evolve W t).momentumMeasure) atTop (𝓝 ∞) ∧
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (|1 - ‖ft (nyCutoff g (scaled χ M) M) p‖ ^ 2| * ‖p‖ ^ j) ∂(Γ.evolve W t).momentumMeasure)
        atTop (𝓝 ∞) := by
  obtain ⟨φ, h1, h2⟩ := exists_family hg hχ
  obtain ⟨h3, h4⟩ := cutoff_weight_fixed W Γ t ht φ h1 j hb
  exact ⟨h3.congr' (h2.mono fun M hM => by rw [hM]), h4.congr' (h2.mono fun M hM => by rw [hM])⟩

/-- For real even `g` and `χ`, `φ̂_M` is real and even. -/
theorem ft_nyCutoff_symm {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) (h1 : ∀ x, (g x).im = 0 ∧ g (-x) = g x)
    (h2 : ∀ p, (χ p).im = 0 ∧ χ (-p) = χ p) {M : ℝ} (hM : 0 < M) (p : Space d) :
    ft (nyCutoff g (scaled χ M) M) (-p) = ft (nyCutoff g (scaled χ M) M) p ∧ (ft (nyCutoff g (scaled χ M) M) p).im = 0 := by
  have hH := isMomentumCutoff_scaled hχ hM
  constructor
  · rw [ft_nyCutoff hg hH, ft_nyCutoff hg hH, ← integral_neg_eq_self]
    congr 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [ft_neg fun x => (h1 x).2, scaled]
    rw [← (h2 (M⁻¹ • (p - (Real.exp (M ^ 2))⁻¹ • u))).2]
    congr 2
    rw [← smul_neg]; congr 1; rw [smul_neg]; abel
  · rw [ft_nyCutoff hg hH, ← Complex.conj_eq_iff_im, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
    congr 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [map_mul, map_pow, scaled, Complex.conj_eq_iff_im.2 (h2 _).1, Complex.conj_eq_iff_im.2 (ft_im (fun x => (h1 x).1) (fun x => (h1 x).2) u)]

theorem error {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) :
    ∃ M₀ > 0, ∀ M ≥ M₀, ∀ (L : ℝ) [Fact (0 < L)] (Γ : DensityMatrix d L) (i : Fin d),
      ∑' k : Mode d, ENNReal.ofReal (‖momentum L k‖ ^ 3 * Γ.N k) < ∞ →
      (Summable fun k : Mode d =>
        (1 - ‖ft (nyCutoff g (scaled χ M) M) (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k) ∧
      Tendsto (fun S : Finset (Mode d) => ((L ^ d)⁻¹ : ℂ) * ∫ x : Torus d L, ContinuousLinearMap.trace
          (Γ.op ∘L (kineticCurrent L S 1 i x -
            kineticCurrent L S (fun k => ft (nyCutoff g (scaled χ M) M) (momentum L k)) i x)))
        atTop (𝓝 ((1 / 2 * (L ^ d)⁻¹ * ∑' k : Mode d,
          (1 - ‖ft (nyCutoff g (scaled χ M) M) (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k : ℝ) : ℂ)) ∧
      ((∀ k, Γ.N (-k) = Γ.N k) → (∀ x, (g x).im = 0 ∧ g (-x) = g x) → (∀ p, (χ p).im = 0 ∧ χ (-p) = χ p) →
        ∑' k : Mode d,
          (1 - ‖ft (nyCutoff g (scaled χ M) M) (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k = 0) := by
  obtain ⟨M₀, h0, h⟩ := bound_eventually hg hχ
  refine ⟨M₀, h0, fun M hM L _ Γ i h3 => ?_⟩
  obtain ⟨a, b, c⟩ := current_error Γ i (ft (nyCutoff g (scaled χ M) M)) (h M hM).2 h3
  exact ⟨a, b, fun hN h1 h2 => c hN (fun p => (ft_nyCutoff_symm hg hχ h1 h2 (h0.trans_le hM) p).1)
    fun p => (ft_nyCutoff_symm hg hχ h1 h2 (h0.trans_le hM) p).2⟩

end NYSupplement

end
