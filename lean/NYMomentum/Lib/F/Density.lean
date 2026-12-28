module

public import NYMomentum.Lib.F.OfLimitState

/-!
# Two-particle density zero implies particle density zero

If `a(v)a(u)Ω = 0` for all `u, v` then the one-particle density matrix `γ` of `Ω` satisfies `∑ ⟨e_j, γ e_j⟩ ≤ 1` for orthonormal `e_j`
(`N_m² = N_m` on `Ω`, tex 1868-1880). Translates of one test function with disjoint supports have the same expectation, so it vanishes, and `ρ = 0`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate FourierTransform

public section

namespace NYMomentum.F

open Shared

variable {d : ℕ} {θ : Word d → ℂ} {μ : Measure (Space d)} (S : LimitState θ μ)

/-- `∑ ‖a(f_j) Ω‖² ≤ n` for orthogonal `f_j` of square norm `n` -/
theorem sum_norm_a_sq_le (h0 : ∀ f g : OneP d, S.a f (S.a g S.Ω) = 0) {m : ℕ} (f : Fin m → OneP d) {n : ℝ} (hn : 0 ≤ n)
    (hf : ∀ j k, ⟪f j, f k⟫_ℂ = if j = k then (n : ℂ) else 0) : ∑ j, ‖S.a (f j) S.Ω‖ ^ 2 ≤ n := by
  set s := ∑ j, ‖S.a (f j) S.Ω‖ ^ 2 with hs
  set ψ : S.H := ∑ j, (S.a (f j)).adjoint (S.a (f j) S.Ω) with hψ
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : ⟪S.Ω, ψ⟫_ℂ = (s : ℂ) := by
    rw [hψ, inner_sum, hs]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; rfl
  have hcar : ∀ j k, S.a (f j) ((S.a (f k)).adjoint (S.a (f k) S.Ω)) = if j = k then (n : ℂ) • S.a (f k) S.Ω else 0 := by
    intro j k
    have h := congrArg (fun A : S.H →L[ℂ] S.H => A (S.a (f k) S.Ω)) (S.car (f j) (f k))
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, h0, map_zero, add_zero] at h
    rw [h, hf]
    split_ifs <;> simp
  have h2 : ⟪ψ, ψ⟫_ℂ = ((n * s : ℝ) : ℂ) := by
    nth_rw 1 [hψ]
    rw [sum_inner, hs, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hψ, map_sum]
    simp only [hcar]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j), inner_smul_right, inner_self_eq_norm_sq_to_K]; rfl
  have h3 : ‖ψ‖ ^ 2 = n * s := by
    rw [inner_self_eq_norm_sq_to_K] at h2
    apply Complex.ofReal_injective
    rw [← h2]; push_cast; rfl
  have h4 : s ≤ ‖ψ‖ := by
    have h5 := norm_inner_le_norm (𝕜 := ℂ) S.Ω ψ
    rw [h1, S.norm_Ω, one_mul, Complex.norm_real, Real.norm_of_nonneg hs0] at h5
    exact h5
  rcases hs0.eq_or_lt with h6 | h6
  · rw [← h6]; exact hn
  · have h7 : s ^ 2 ≤ n * s := h3 ▸ pow_le_pow_left₀ hs0 h4 2
    nlinarith

theorem inner_ccLp (f g : Cc d) : ⟪ccLp f, ccLp g⟫_ℂ = ∫ x, conj (f.1 x) * g.1 x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ccLp f, coeFn_ccLp g] with x h h'
  rw [h, h', RCLike.inner_apply, mul_comm]

theorem inner_ccLp_eq_zero {f g : Cc d} (h : ∀ x, f.1 x = 0 ∨ g.1 x = 0) : ⟪ccLp f, ccLp g⟫_ℂ = 0 := by
  rw [inner_ccLp]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  rcases h x with h | h <;> simp [h]

/-- translation invariance of the one-particle density matrix -/
theorem norm_a_tr (x : Space d) (f : Cc d) : ‖S.a (ccLp (tr x f)) S.Ω‖ ^ 2 = ‖S.a (ccLp f) S.Ω‖ ^ 2 := by
  rw [two_point_cc, two_point_cc]
  have hac := (Measure.absolutelyContinuous_of_le (scaled_le S.pauli)).ae_le
  refine integral_congr_ae ?_
  filter_upwards [hac (coeFn_fs f), hac (coeFn_fs (tr x f))] with ξ h h'
  rw [h, h', fourier_tr]
  simp [norm_chr]

/-- a normal ordered state without pairs has no particles -/
theorem a_ccLp_eq_zero (hd : 1 ≤ d) (h0 : ∀ f g : OneP d, S.a f (S.a g S.Ω) = 0) (f : Cc d) : S.a (ccLp f) S.Ω = 0 := by
  obtain ⟨ρ, hρ, hf⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ x, f.1 x ≠ 0 → ‖x‖ ≤ ρ := by
    obtain ⟨ρ, hρ⟩ := f.2.2.isCompact.isBounded.exists_norm_le
    exact ⟨|ρ|, abs_nonneg ρ, fun x hx => (hρ x (subset_tsupport _ hx)).trans (le_abs_self ρ)⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨c, hc⟩ := NormedSpace.exists_lt_norm ℝ (Space d) (2 * ρ)
  have hdis : ∀ j k : ℕ, j ≠ k → ⟪ccLp (tr ((j : ℝ) • c) f), ccLp (tr ((k : ℝ) • c) f)⟫_ℂ = 0 := by
    intro j k hjk
    refine inner_ccLp_eq_zero fun x => ?_
    by_contra hcon
    push Not at hcon
    have h1 := hf _ hcon.1
    have h2 := hf _ hcon.2
    have h3 : ((j : ℝ) - k) • c = (x - (k : ℝ) • c) - (x - (j : ℝ) • c) := by rw [sub_smul]; abel
    have h4 : ‖((j : ℝ) - k) • c‖ ≤ 2 * ρ := by rw [h3]; exact (norm_sub_le _ _).trans (by linarith)
    have h5 : (1 : ℝ) ≤ |(j : ℝ) - k| := by
      have h6 : (1 : ℤ) ≤ |(j : ℤ) - k| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hjk))
      exact_mod_cast h6
    rw [norm_smul, Real.norm_eq_abs] at h4
    nlinarith [norm_nonneg c]
  have h1 : ∀ m : ℕ, (m : ℝ) * ‖S.a (ccLp f) S.Ω‖ ^ 2 ≤ ‖ccLp f‖ ^ 2 := by
    intro m
    have h2 := sum_norm_a_sq_le S h0 (fun j : Fin m => ccLp (tr (((j : ℕ) : ℝ) • c) f)) (n := ‖ccLp f‖ ^ 2) (sq_nonneg _) fun j k => by
      split_ifs with hjk
      · subst hjk
        rw [inner_self_eq_norm_sq_to_K, norm_ccLp_tr]; push_cast; rfl
      · exact hdis j k fun h => hjk (Fin.ext h)
    simpa [norm_a_tr] using h2
  by_contra hcon
  have h2 : 0 < ‖S.a (ccLp f) S.Ω‖ ^ 2 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (‖ccLp f‖ ^ 2 / ‖S.a (ccLp f) S.Ω‖ ^ 2)
  rw [div_lt_iff₀ h2] at hm
  exact absurd (h1 m) (not_le.2 hm)

/-- the density vanishes -/
theorem measure_univ_eq_zero [IsFiniteMeasure μ] (φ : Mollifier d) (h : ∀ f : Cc d, S.a (ccLp f) S.Ω = 0) : μ Set.univ = 0 := by
  have h1 : ∀ η : {η : ℝ // 0 < η}, √((scaled μ).real Set.univ) = √(mErr (scaled μ) φ η) := fun η => by
    have h2 := (toM S).norm_vec_sub_moll φ η 0
    have h3 : (toM S).an (fs (φ.at η 0)) (toM S).Ω = 0 := by
      change anS S (fs (φ.at η 0)) S.Ω = 0
      rw [anS_fs, h]
    rwa [h3, sub_zero, (toM S).norm_vec] at h2
  have h2 : √((scaled μ).real Set.univ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr h1) (MState.tendsto_sqrt_mErr (scaled μ) φ)
  rw [Real.sqrt_eq_zero measureReal_nonneg, measureReal_eq_zero_iff, scaled, Measure.map_apply measurable_scale MeasurableSet.univ,
    Set.preimage_univ] at h2
  exact h2

end NYMomentum.F

end
