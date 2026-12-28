module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import NYMomentum.Defs.DensityMatrixN
public import NYMomentum.Defs.IsPartition
public import NYMomentum.Lib.I.FreeLimit
public import NYMomentum.Lib.L.Stationary

/-!
# Differentiation of the pressure in the inverse temperature

In the joint eigenbasis of energy and momentum the partition function is `∑_i exp(-(s e_i - c_i))`, where only the
factor of `e_i` depends on the inverse temperature `s`. The derived series is dominated near `s₀` by the
partition functions at `s₀ / 4` and `2 s₀`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.L

/-- The bound for the derived terms. -/
theorem abs_mul_exp_le {s₀ s x : ℝ} (hs₀ : 0 < s₀) (hs : |s - s₀| < s₀ / 2) :
    |x| * Real.exp (-(s * x)) ≤
      4 / s₀ * (Real.exp (-(s₀ / 4 * x)) + Real.exp (-(2 * s₀ * x))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  have h3 : |x| ≤ 4 / s₀ * Real.exp (s₀ / 4 * |x|) := by
    have h := Real.add_one_le_exp (s₀ / 4 * |x|)
    have h4 : |x| = 4 / s₀ * (s₀ / 4 * |x|) := by field_simp
    calc |x| = 4 / s₀ * (s₀ / 4 * |x|) := h4
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc |x| * Real.exp (-(s * x))
      ≤ 4 / s₀ * Real.exp (s₀ / 4 * |x|) * Real.exp (-(s * x)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = 4 / s₀ * Real.exp (s₀ / 4 * |x| - s * x) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total 0 x with hx | hx
        · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
          rw [abs_of_nonneg hx]
          nlinarith
        · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
          rw [abs_of_nonpos hx]
          nlinarith

/-- Termwise differentiation of the logarithm of a partition function. -/
theorem hasDerivAt_log_partition {ι : Type*} {e c : ι → ℝ} {F : ℝ → ℝ}
    (h : ∀ s > 0, HasSum (fun i => Real.exp (-(s * e i - c i))) (Real.exp (F s))) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    (Summable fun i => e i * (Real.exp (-(s₀ * e i - c i)) / Real.exp (F s₀))) ∧
      HasDerivAt F (-∑' i, e i * (Real.exp (-(s₀ * e i - c i)) / Real.exp (F s₀))) s₀ := by
  set u : ι → ℝ := fun i =>
    4 / s₀ * (Real.exp (-(s₀ / 4 * e i - c i)) + Real.exp (-(2 * s₀ * e i - c i))) with hu
  have hus : Summable u :=
    ((h (s₀ / 4) (by positivity)).summable.add (h (2 * s₀) (by positivity)).summable).mul_left _
  have hbd (i : ι) (s : ℝ) (hs : s ∈ Metric.ball s₀ (s₀ / 2)) :
      ‖-e i * Real.exp (-(s * e i - c i))‖ ≤ u i := by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have h1 := mul_le_mul_of_nonneg_right (abs_mul_exp_le (x := e i) hs₀ hs) (Real.exp_pos (c i)).le
    rw [mul_assoc, ← Real.exp_add, mul_assoc (4 / s₀), add_mul, ← Real.exp_add, ← Real.exp_add] at h1
    rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, hu]
    simpa only [neg_sub, neg_add_eq_sub] using h1
  have hder (i : ι) (s : ℝ) (_ : s ∈ Metric.ball s₀ (s₀ / 2)) :
      HasDerivAt (fun s => Real.exp (-(s * e i - c i))) (-e i * Real.exp (-(s * e i - c i))) s := by
    have h1 : HasDerivAt (fun s : ℝ => -(s * e i - c i)) (-e i) s :=
      ((hasDerivAt_mul_const (e i)).sub_const (c i)).fun_neg
    rw [mul_comm]
    exact h1.exp
  have hmem : s₀ ∈ Metric.ball s₀ (s₀ / 2) := Metric.mem_ball_self (by positivity)
  have hD := hasDerivAt_tsum_of_isPreconnected hus Metric.isOpen_ball
    (convex_ball s₀ (s₀ / 2)).isPreconnected hder hbd hmem (h s₀ hs₀).summable hmem
  have hsum : Summable fun i => -e i * Real.exp (-(s₀ * e i - c i)) :=
    hus.of_norm_bounded fun i => hbd i s₀ hmem
  have h1 : (fun i => e i * (Real.exp (-(s₀ * e i - c i)) / Real.exp (F s₀))) =
      fun i => -(-e i * Real.exp (-(s₀ * e i - c i))) / Real.exp (F s₀) := by
    funext i; ring
  refine ⟨h1 ▸ hsum.neg.div_const _, ?_⟩
  have h2 : -∑' i, e i * (Real.exp (-(s₀ * e i - c i)) / Real.exp (F s₀)) =
      (∑' i, -e i * Real.exp (-(s₀ * e i - c i))) / ∑' i, Real.exp (-(s₀ * e i - c i)) := by
    rw [h1, tsum_div_const, tsum_neg, (h s₀ hs₀).tsum_eq]
    ring
  rw [h2]
  refine (hD.log (by rw [(h s₀ hs₀).tsum_eq]; exact (Real.exp_pos _).ne')).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs₀] with s hs
  rw [(h s hs).tsum_eq, Real.log_exp]

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- `∑_k N(k)` is the mean particle number. -/
theorem hasSum_N {βs : ℝ} {W : Interaction d R} {m : Multipliers d L βs}
    {S : Set ℕ} {Γ : DensityMatrix d L} (E : EigenState (localK W m) S Γ)
    (hN : Summable fun i => E.p i * i.1) : HasSum (fun k => Γ.N k) (∑' i, E.p i * i.1) := by
  have hV : 0 < L ^ d := pow_pos Fact.out d
  have h1 := E.density_eq
  have h2 := NYMomentum.E.lintegral_momentumMeasure Γ (e := fun _ => 1) continuous_const
  simp only [ENNReal.ofReal_one, mul_one, lintegral_const, one_mul] at h2
  rw [DensityMatrix.density, h2, ← mul_assoc, ← ENNReal.ofReal_mul hV.le, mul_inv_cancel₀ hV.ne',
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_tsum_of_nonneg
      (fun i => mul_nonneg (E.p_nonneg i) (Nat.cast_nonneg _)) hN] at h1
  have h3 : Summable fun k => Γ.N k :=
    (ENNReal.summable_toReal (h1.trans_ne ENNReal.ofReal_ne_top)).congr fun k =>
      ENNReal.toReal_ofReal (I.N_nonneg Γ k)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => I.N_nonneg Γ k) h3,
    ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun k => I.N_nonneg Γ k)
      (tsum_nonneg fun i => mul_nonneg (E.p_nonneg i) (Nat.cast_nonneg _))] at h1
  exact h1 ▸ h3.hasSum

/-- The derivative of `log Z` in the inverse temperature. -/
theorem derivative_log_partition (W : Interaction 3 R) (hL : 2 * R < L) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space 3,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) (l0 : ℝ) (l : Space 3) (logZ : ℝ → ℝ)
    (hZ : ∀ l4 (h4 : 0 < l4), IsPartition W L l0 l h4 (Real.exp (logZ l4))) {l4 : ℝ} (h4 : 0 < l4)
    (Γ : DensityMatrix 3 L)
    (hΓ : IsGrandCanonical (homK W L l4 (l0 / l4) (l4⁻¹ • l)) (isSelfAdjoint_homK W L h4 _ _) Γ) :
    (Summable fun k => Γ.N k) ∧ ∃ e, 0 ≤ e ∧
      Γ.expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) = ENNReal.ofReal e ∧
      HasDerivAt logZ (-(e - B * ∑' k, Γ.N k)) l4 := by
  obtain ⟨κ, b, e, Q, hb⟩ := exists_joint_basis W L
  set c : (Σ n, κ n) → ℝ := fun i => ⟪l, momentum L (Q i)⟫_ℝ + l0 * i.1 with hc
  have hgr (s : ℝ) (hs : 0 < s) (i : Σ n, κ n) :
      (b i.1 i.2, ((s * e i - c i : ℝ) : ℂ) • b i.1 i.2) ∈
        (homK W L s (l0 / s) (s⁻¹ • l) i.1).graph := by
    have h := mem_graph_homK_of_joint (hb i) s (l0 / s) (s⁻¹ • l)
    have h1 : s * (e i - ⟪s⁻¹ • l, momentum L (Q i)⟫_ℝ - l0 / s * i.1) = s * e i - c i := by
      rw [real_inner_smul_left, hc]; field_simp; ring
    rwa [h1] at h
  have hsum (s : ℝ) (hs : s > 0) :
      HasSum (fun i => Real.exp (-(s * e i - c i))) (Real.exp (logZ s)) := by
    obtain ⟨T, hT, hTr, -⟩ := hZ s hs
    have h1 : ∑' i : Σ n, κ n, ENNReal.ofReal (Real.exp (-(s * e i - c i))) =
        ENNReal.ofReal (Real.exp (logZ s)) := by
      rw [← hTr, tsum_sigma fun (n : ℕ) (k : κ n) =>
        ENNReal.ofReal (Real.exp (-(s * e ⟨n, k⟩ - c ⟨n, k⟩)))]
      exact tsum_congr fun n => (negExp_in_basis hs W _ _ (b n) _ (fun k => hgr s hs ⟨n, k⟩) (hT n)).2.symm
    have h2 : Summable fun i => Real.exp (-(s * e i - c i)) :=
      (ENNReal.summable_toReal (h1.trans_ne ENNReal.ofReal_ne_top)).congr fun i =>
        ENNReal.toReal_ofReal (Real.exp_pos _).le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (Real.exp_pos _).le) h2,
      ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun i => (Real.exp_pos _).le) (Real.exp_pos _).le] at h1
    exact h1 ▸ h2.hasSum
  obtain ⟨hs1, hder⟩ := hasDerivAt_log_partition hsum h4
  obtain ⟨Z, hZ0, hZs, hop⟩ := grand_in_basis h4 W (l0 / l4) (l4⁻¹ • l) b _ (hgr l4 h4) hΓ
  have hZe : Z = Real.exp (logZ l4) := hZs.unique (hsum l4 h4)
  subst hZe
  set p : (Σ n, κ n) → ℝ := fun i => Real.exp (-(l4 * e i - c i)) / Real.exp (logZ l4) with hp
  let E : EigenState (localK W (I.constM L l4 (l0 / l4) (l4⁻¹ • l))) Set.univ Γ :=
    { κ := κ
      b := b
      lam := fun i => l4 * e i - c i
      eig := fun i => by rw [← homK_eq_localK_apply W h4]; exact hgr l4 h4 i
      Z := Real.exp (logZ l4)
      Z_pos := Real.exp_pos _
      p := p
      p_of_mem := fun _ _ => rfl
      p_of_notMem := fun i hi => absurd (Set.mem_univ _) hi
      hasSum_p := by
        have h := hZs.div_const (Real.exp (logZ l4))
        rwa [div_self (Real.exp_pos _).ne'] at h
      op_single := hop }
  have hNs : Summable fun i : Σ n, κ n => p i * i.1 :=
    (E.summable_of_coercive h4 (half_pos h4) (fun _ _ => le_rfl)
      (coercive_constM W hL hS h4 (l0 / l4) (l4⁻¹ • l))).1
  have hNk : HasSum (fun k => Γ.N k) (∑' i : Σ n, κ n, p i * i.1) := hasSum_N E hNs
  have hgr1 (i : Σ n, κ n) :
      (b i.1 i.2, ((e i + B * i.1 : ℝ) : ℂ) • b i.1 i.2) ∈ (homK W L 1 (-B) 0 i.1).graph := by
    have h := mem_graph_homK_of_joint (hb i) 1 (-B) 0
    have h1 : 1 * (e i - ⟪(0 : Space 3), momentum L (Q i)⟫_ℝ - -B * i.1) = e i + B * i.1 := by
      rw [inner_zero_left]; ring
    rwa [h1] at h
  have hlam (i : Σ n, κ n) : 0 ≤ e i + B * i.1 :=
    eigenvalue_nonneg W hL hB hS ((b i.1).orthonormal.1 i.2) (hgr1 i)
  have hocc (i : Σ n, κ n) : occ Γ (b i.1 i.2) = p i := by
    have h : ⟪(lp.single 2 i.1 (b i.1 i.2) : Fock 3 L), lp.single 2 i.1 (b i.1 i.2)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, lp.norm_single (by norm_num), (b i.1).orthonormal.1 i.2]
      simp
    rw [occ, hop, inner_smul_right, h, mul_one, Complex.ofReal_re]
  have hpn (i : Σ n, κ n) : 0 ≤ p i := div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hs2 : Summable fun i : Σ n, κ n => (e i + B * i.1) * p i :=
    (hs1.add (hNs.mul_left B)).congr fun i => by ring
  refine ⟨hNk.summable, ∑' i : Σ n, κ n, (e i + B * i.1) * p i,
    tsum_nonneg fun i => mul_nonneg (hlam i) (hpn i), ?_, ?_⟩
  · rw [expect_eq_tsum b _ hgr1 hlam,
      ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hlam i) (hpn i)) hs2]
    exact tsum_congr fun i => by rw [hocc]
  · have h1 : ∑' i : Σ n, κ n, (e i + B * i.1) * p i =
        ∑' i, e i * p i + B * ∑' i : Σ n, κ n, p i * i.1 := by
      rw [← tsum_mul_left, ← hs1.tsum_add (hNs.mul_left B)]
      exact tsum_congr fun i => by ring
    rw [h1, hNk.tsum_eq, add_sub_cancel_right]
    exact hder

end NYMomentum.L

end
