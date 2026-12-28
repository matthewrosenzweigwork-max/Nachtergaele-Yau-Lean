module

public import NYMomentum.Lib.I.Kms
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Two abstract limit lemmas

* `tendsto_inner_functional`: if `A_j → T` strongly, `0 ≤ A_j ≤ 1`, then `⟪e, φ(A_j) e⟫` converges
  to `∫ φ(τ)`, for `φ` continuous on `[0,1]` and `T` multiplication by `τ`.
* `tendsto_resolvent`: strong convergence of the resolvents of semiclassical form operators.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A polynomial with real coefficients of a bounded operator. -/
@[expose] noncomputable def pOp (P : Polynomial ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ((P.coeff k : ℝ) : ℂ) • A ^ k

theorem pOp_apply (P : Polynomial ℝ) (A : H →L[ℂ] H) (u : H) :
    pOp P A u = ∑ k ∈ Finset.range (P.natDegree + 1), ((P.coeff k : ℝ) : ℂ) • (A ^ k) u := by
  exact map_sum (ContinuousLinearMap.apply ℂ H u) _ _

theorem pow_succ_apply (A : H →L[ℂ] H) (k : ℕ) (u : H) : (A ^ (k + 1)) u = A ((A ^ k) u) := by
  rw [pow_succ']; rfl

theorem pow_eigenvector {A : H →L[ℂ] H} {u : H} {z : ℝ} (h : A u = (z : ℂ) • u) (k : ℕ) :
    (A ^ k) u = ((z ^ k : ℝ) : ℂ) • u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ_apply, ih, map_smul, h, smul_smul, ← Complex.ofReal_mul,
      pow_succ]

theorem pOp_eigenvector (P : Polynomial ℝ) {A : H →L[ℂ] H} {u : H} {z : ℝ}
    (h : A u = (z : ℂ) • u) : pOp P A u = ((P.eval z : ℝ) : ℂ) • u := by
  rw [pOp_apply, Polynomial.eval_eq_sum_range, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_eigenvector h, smul_smul, Complex.ofReal_mul]

/-- A diagonal operator with small entries is small. -/
theorem norm_apply_le_of_diagonal {κ : Type*} (b : HilbertBasis κ ℂ H) {S : H →L[ℂ] H} {s : κ → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) (hS : ∀ a, S (b a) = (s a : ℂ) • b a) (hs : ∀ a, |s a| ≤ ε) (u : H) :
    ‖S u‖ ≤ ε * ‖u‖ := by
  have h1 : HasSum (fun a => (s a : ℂ) • (b.repr u a • b a)) (S u) := by
    refine ((b.hasSum_repr u).mapL S).congr_fun fun a => ?_
    rw [map_smul, hS, smul_comm]
  have h2 (a : κ) : b.repr (S u) a = (s a : ℂ) * b.repr u a := by
    rw [HilbertBasis.repr_apply_apply]
    refine ((h1.mapL (innerSL ℂ (b a))).unique (hasSum_single a fun a' ha' => ?_)).trans ?_
    · simp only [innerSL_apply_apply, inner_smul_right, b.orthonormal.2 ha'.symm, mul_zero]
    · simp only [innerSL_apply_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
        b.orthonormal.1 a]
      simp
  have h3 : ‖S u‖ ^ 2 ≤ (ε * ‖u‖) ^ 2 := by
    rw [mul_pow, ← b.repr.norm_map (S u), ← b.repr.norm_map u]
    have e1 := lp.norm_rpow_eq_tsum (p := 2) (by simp) (b.repr (S u))
    have e2 := lp.norm_rpow_eq_tsum (p := 2) (by simp) (b.repr u)
    have s1 := (lp.memℓp (b.repr (S u))).summable (by simp)
    have s2 := (lp.memℓp (b.repr u)).summable (by simp)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at e1 e2 s1 s2
    rw [e1, e2, ← tsum_mul_left]
    refine s1.tsum_le_tsum (fun a => ?_) (s2.mul_left _)
    rw [h2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hs a) 2) (by positivity)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h3

theorem tendsto_pow_apply {A : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H} (hA : ∀ j, ‖A j‖ ≤ 1)
    (h : ∀ u, Tendsto (fun j => A j u) atTop (𝓝 (T u))) (k : ℕ) (u : H) :
    Tendsto (fun j => (A j ^ k) u) atTop (𝓝 ((T ^ k) u)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Tendsto (fun j => A j ((A j ^ k) u - (T ^ k) u)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 ih)
      exact ((A j).le_of_opNorm_le (hA j) _).trans_eq (one_mul _)
    have h2 := h1.add (h ((T ^ k) u))
    rw [zero_add] at h2
    refine (h2.congr fun j => ?_).trans_eq ?_
    · rw [← map_add, sub_add_cancel, pow_succ_apply]
    · rw [pow_succ_apply]

/-- Continuous functions of strongly convergent resolvents. -/
theorem tendsto_inner_functional {A G : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H} (hA : ∀ j, ‖A j‖ ≤ 1)
    (h : ∀ u, Tendsto (fun j => A j u) atTop (𝓝 (T u))) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc 0 1))
    (hdiag : ∀ j, ∃ (κ : Type) (b : HilbertBasis κ ℂ H) (z : κ → ℝ), ∀ a, z a ∈ Set.Icc (0 : ℝ) 1 ∧
      A j (b a) = (z a : ℂ) • b a ∧ G j (b a) = ((φ (z a) : ℝ) : ℂ) • b a)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : Ω → ℝ}
    (hτ : Measurable τ) (hτ1 : ∀ᵐ x ∂μ, τ x ∈ Set.Icc (0 : ℝ) 1)
    (hφτ : AEStronglyMeasurable (fun x => φ (τ x)) μ) {e : H} (he : ‖e‖ = 1)
    (hT : ∀ k : ℕ, ⟪e, (T ^ k) e⟫_ℂ = ((∫ x, τ x ^ k ∂μ : ℝ) : ℂ)) :
    Tendsto (fun j => (⟪e, G j e⟫_ℂ).re) atTop (𝓝 (∫ x, φ (τ x) ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ (ε / 4) (by positivity)
  have h1 : Tendsto (fun j => (⟪e, pOp P (A j) e⟫_ℂ).re) atTop (𝓝 (⟪e, pOp P T e⟫_ℂ).re) := by
    refine (Complex.continuous_re.tendsto _).comp (Tendsto.inner tendsto_const_nhds ?_)
    simp only [pOp_apply]
    exact tendsto_finsetSum _ fun k _ => (tendsto_pow_apply hA h k e).const_smul _
  have hint (k : ℕ) : Integrable (fun x => τ x ^ k) μ := by
    refine Integrable.of_bound (hτ.pow_const k).aestronglyMeasurable 1 ?_
    filter_upwards [hτ1] with x hx
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
    exact pow_le_one₀ hx.1 hx.2
  have h2 : (⟪e, pOp P T e⟫_ℂ).re = ∫ x, P.eval (τ x) ∂μ := by
    simp only [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum _ fun k _ => (hint k).const_mul _, pOp_apply, inner_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, hT, ← Complex.ofReal_mul, Complex.ofReal_re, integral_const_mul]
  have hPint : Integrable (fun x => P.eval (τ x)) μ := by
    simp only [Polynomial.eval_eq_sum_range]
    exact integrable_finsetSum _ fun k _ => (hint k).const_mul _
  have hdiff : ∀ᵐ x ∂μ, ‖P.eval (τ x) - φ (τ x)‖ ≤ ε / 4 := by
    filter_upwards [hτ1] with x hx
    exact (hP _ hx).le
  have hφint : Integrable (fun x => φ (τ x)) μ := by
    have h5 : Integrable (fun x => P.eval (τ x) - φ (τ x)) μ :=
      Integrable.of_bound (hPint.aestronglyMeasurable.sub hφτ) (ε / 4) hdiff
    refine (hPint.sub h5).congr (.of_forall fun x => ?_)
    simp
  have h3 : |(∫ x, P.eval (τ x) ∂μ) - ∫ x, φ (τ x) ∂μ| ≤ ε / 4 := by
    rw [← integral_sub hPint hφint, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const hdiff).trans (by simp)
  have h4 (j : ℕ) : |(⟪e, G j e⟫_ℂ).re - (⟪e, pOp P (A j) e⟫_ℂ).re| ≤ ε / 4 := by
    obtain ⟨κ, b, z, hz⟩ := hdiag j
    have h5 := norm_apply_le_of_diagonal b (S := G j - pOp P (A j))
      (s := fun a => φ (z a) - P.eval (z a)) (ε := ε / 4) (by positivity) (fun a => ?_)
      (fun a => ?_) e
    · rw [← Complex.sub_re, ← inner_sub_right]
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [he, one_mul]
      refine le_trans ?_ (h5.trans_eq (by rw [he, mul_one]))
      exact le_rfl
    · change G j (b a) - pOp P (A j) (b a) = _
      rw [(hz a).2.2, pOp_eigenvector P (hz a).2.1, ← sub_smul, Complex.ofReal_sub]
    · rw [abs_sub_comm]; exact (hP _ (hz a).1).le
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h1) (ε / 4) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have h6 := hN j hj
  rw [Real.dist_eq, h2] at h6
  rw [Real.dist_eq]
  have h7 := h4 j
  rw [abs_le] at h3 h7
  rw [abs_lt] at h6 ⊢
  constructor <;> linarith

section Resolvent

variable {ι σ : Type*} [Fintype σ] (e : HilbertBasis ι ℂ H)

/-- `D_i` is the diagonal operator with entries `q i` applied to `u`. -/
@[expose] def IsMom (q : σ → ι → ℝ) (u : H) (D : σ → H) : Prop :=
  ∀ i l, ⟪e l, D i⟫_ℂ = (q i l : ℂ) * ⟪e l, u⟫_ℂ

/-- The one-particle form with coefficients `B`, `X`, `Z`. -/
@[expose] noncomputable def oForm (B : H →L[ℂ] H) (X : σ → H →L[ℂ] H) (Z : H →L[ℂ] H) (f g : H)
    (Df Dg : σ → H) : ℂ :=
  (1 / 2 : ℂ) * ∑ i, ⟪Df i, B (Dg i)⟫_ℂ
    - (1 / 2 : ℂ) * ∑ i, (⟪f, X i (Dg i)⟫_ℂ + ⟪Df i, X i g⟫_ℂ) - ⟪f, Z g⟫_ℂ

omit [Fintype σ] in
theorem isMom_sub {q : σ → ι → ℝ} {u u' : H} {D D' : σ → H} (h : IsMom e q u D)
    (h' : IsMom e q u' D') : IsMom e q (u - u') (D - D') := fun i l => by
  rw [Pi.sub_apply, inner_sub_right, inner_sub_right, h, h', mul_sub]

omit [Fintype σ] in
/-- Vectors with finitely many coefficients. -/
theorem exists_span_approx {q : ℕ → σ → ι → ℝ} {p : σ → ℝ}
    (hq : ∀ i l, Tendsto (fun j => q j i l) atTop (𝓝 (p i))) {s : H}
    (hs : s ∈ Submodule.span ℂ (Set.range e)) :
    ∃ E : ℕ → σ → H, (∀ j, IsMom e (q j) s (E j)) ∧
      (∀ i, Tendsto (fun j => E j i) atTop (𝓝 ((p i : ℂ) • s))) ∧
      ∀ j u D, IsMom e (q j) u D → ∀ i, ⟪D i, s⟫_ℂ = ⟪u, E j i⟫_ℂ := by
  classical
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    refine ⟨fun j i => (q j i l : ℂ) • e l, fun j i l' => ?_, fun i => ?_, fun j u D hD i => ?_⟩
    · rw [inner_smul_right]
      by_cases h : l' = l
      · rw [h]
      · rw [e.orthonormal.2 h, mul_zero, mul_zero]
    · exact ((Complex.continuous_ofReal.tendsto _).comp (hq i l)).smul_const _
    · rw [← inner_conj_symm, hD, map_mul, Complex.conj_ofReal, inner_conj_symm, inner_smul_right]
  | zero =>
    exact ⟨fun _ _ => 0, fun j i l => by simp, fun i => by simp, fun j u D _ i => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨E, h1, h2, h3⟩ := hx
    obtain ⟨F, g1, g2, g3⟩ := hy
    refine ⟨fun j i => E j i + F j i, fun j i l => ?_, fun i => ?_, fun j u D hD i => ?_⟩
    · rw [inner_add_right, inner_add_right, h1, g1, mul_add]
    · rw [smul_add]; exact (h2 i).add (g2 i)
    · rw [inner_add_right, inner_add_right, h3 j u D hD, g3 j u D hD]
  | smul c x _ hx =>
    obtain ⟨E, h1, h2, h3⟩ := hx
    refine ⟨fun j i => c • E j i, fun j i l => ?_, fun i => ?_, fun j u D hD i => ?_⟩
    · rw [inner_smul_right, inner_smul_right, h1]; ring
    · rw [smul_comm]; exact (h2 i).const_smul c
    · rw [inner_smul_right, inner_smul_right, h3 j u D hD]

theorem dense_span (e : HilbertBasis ι ℂ H) : Dense (Submodule.span ℂ (Set.range e) : Set H) := by
  have := e.dense_span
  rwa [← Submodule.dense_iff_topologicalClosure_eq_top] at this

omit [Fintype σ] in
/-- `(p - P_j)* r` is small in the form norm, uniformly. -/
theorem eventually_inner_le {q : ℕ → σ → ι → ℝ} {p : σ → ℝ}
    (hq : ∀ i l, Tendsto (fun j => q j i l) atTop (𝓝 (p i))) (r : H) (i : σ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ (u : H) (D : σ → H) (N : ℝ), IsMom e (q j) u D → ‖u‖ ≤ N →
      ‖D i‖ ≤ N → ‖⟪(p i : ℂ) • u - D i, r⟫_ℂ‖ ≤ ε * N := by
  set M := |p i| + 1 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨s, hs, hrs⟩ := Metric.dense_iff.1 (dense_span e) r (ε / (2 * M)) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm] at hs
  obtain ⟨E, h1, h2, h3⟩ := exists_span_approx e hq hrs
  have h4 := (tendsto_iff_norm_sub_tendsto_zero.1 (h2 i)).eventually_le_const
    (show (0 : ℝ) < ε / 2 by positivity)
  filter_upwards [h4] with j hj u D N hD hu hDi
  have hN : 0 ≤ N := (norm_nonneg _).trans hu
  have e1 : ⟪(p i : ℂ) • u - D i, r⟫_ℂ =
      ⟪(p i : ℂ) • u - D i, r - s⟫_ℂ + ⟪u, (p i : ℂ) • s - E j i⟫_ℂ := by
    rw [inner_sub_right, inner_sub_right u, inner_sub_left _ _ s, h3 j u D hD i, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have b1 : ‖⟪(p i : ℂ) • u - D i, r - s⟫_ℂ‖ ≤ (M * N) * (ε / (2 * M)) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hM, add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) hDi
    · rw [norm_sub_rev]; exact hs.le
  have b2 : ‖⟪u, (p i : ℂ) • s - E j i⟫_ℂ‖ ≤ N * (ε / 2) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul hu ?_ (norm_nonneg _) hN)
    rw [norm_sub_rev]; exact hj
  have b3 : (M * N) * (ε / (2 * M)) = N * (ε / 2) := by field_simp
  linarith

/-- **Semiclassical strong resolvent convergence.** The operators `P_{j,i}` are diagonal in the
basis `e`, with entries converging to `p_i`; `A_j` is the resolvent of the form with bounded
coefficients `B, X, Z`; it converges strongly to the inverse of the symbol at `p`. -/
theorem tendsto_resolvent {q : ℕ → σ → ι → ℝ} {p : σ → ℝ}
    (hq : ∀ i l, Tendsto (fun j => q j i l) atTop (𝓝 (p i))) {B Z T : H →L[ℂ] H}
    {X : σ → H →L[ℂ] H} {C c : ℝ} (hc : 0 < c) {A : ℕ → H →L[ℂ] H} (hA : ∀ j, ‖A j‖ ≤ 1)
    (hweak : ∀ j h, ∃ D, IsMom e (q j) (A j h) D ∧ ∀ v Dv, IsMom e (q j) v Dv →
      oForm B X Z v (A j h) Dv D + (C : ℂ) * ⟪v, A j h⟫_ℂ = ⟪v, h⟫_ℂ)
    (hcoer : ∀ j u D, IsMom e (q j) u D →
      c * (‖u‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) ≤ (oForm B X Z u u D D).re + C * ‖u‖ ^ 2)
    {S : H →L[ℂ] H} (hS : ∀ g, S g = (1 / 2 : ℂ) • ∑ i, ((p i : ℂ) ^ 2) • B g -
      ∑ i, (p i : ℂ) • X i g + (C : ℂ) • g - Z g)
    (hTS : ∀ g, T (S g) = g) (hST : ∀ g, S (T g) = g) (h : H) :
    Tendsto (fun j => A j h) atTop (𝓝 (T h)) := by
  have hdense : Dense (S '' (Submodule.span ℂ (Set.range e) : Set H)) :=
    (Function.Surjective.denseRange fun g => ⟨T g, hST g⟩).dense_image S.continuous (dense_span e)
  -- convergence on the dense set
  have key : ∀ g ∈ Submodule.span ℂ (Set.range e),
      Tendsto (fun j => A j (S g)) atTop (𝓝 g) := by
    intro g hg
    obtain ⟨E, E1, E2, E3⟩ := exists_span_approx e hq hg
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    set K := ‖B‖ + (∑ i, ‖X i‖) + 1 with hK
    have hXK (i : σ) : ‖X i‖ ≤ K := by
      have := Finset.single_le_sum (f := fun i => ‖X i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
      have hB := norm_nonneg B
      linarith
    have hBK : ‖B‖ ≤ K := by
      have : 0 ≤ ∑ i, ‖X i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    have hK0 : 0 < K := by
      have : 0 ≤ ∑ i, ‖X i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hB := norm_nonneg B
      linarith
    set n := (Fintype.card σ : ℝ) + 1 with hn
    have hn0 : 0 < n := by positivity
    set δ := c * ε / (4 * n) with hδ
    have hδ0 : 0 < δ := by positivity
    have ev1 : ∀ᶠ j in atTop, ∀ i, ∀ (u : H) (D : σ → H) (N : ℝ), IsMom e (q j) u D → ‖u‖ ≤ N →
        ‖D i‖ ≤ N → ‖⟪(p i : ℂ) • u - D i, (p i : ℂ) • B g - X i g⟫_ℂ‖ ≤ δ * N :=
      eventually_all.2 fun i => eventually_inner_le e hq _ i hδ0
    have ev2 : ∀ᶠ j in atTop, ∀ i, ‖E j i - (p i : ℂ) • g‖ ≤ δ / K :=
      eventually_all.2 fun i =>
        (tendsto_iff_norm_sub_tendsto_zero.1 (E2 i)).eventually_le_const (by positivity)
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (ev1.and ev2)
    refine ⟨j₀, fun j hj => ?_⟩
    obtain ⟨a1, a2⟩ := hj₀ j hj
    obtain ⟨D, hD, hw⟩ := hweak j (S g)
    set w := A j (S g) - g with hwdef
    set Dw := D - E j with hDw
    have hDw' : IsMom e (q j) w Dw := isMom_sub e hD (E1 j)
    set N := √(‖w‖ ^ 2 + ∑ i, ‖Dw i‖ ^ 2) with hN
    have hNsq : N ^ 2 = ‖w‖ ^ 2 + ∑ i, ‖Dw i‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hwN : ‖w‖ ≤ N := by
      refine Real.le_sqrt_of_sq_le ?_
      have : 0 ≤ ∑ i, ‖Dw i‖ ^ 2 := by positivity
      linarith
    have hDN (i : σ) : ‖Dw i‖ ≤ N := by
      refine Real.le_sqrt_of_sq_le ?_
      have := Finset.single_le_sum (f := fun i => ‖Dw i‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ i)
      have h0 : 0 ≤ ‖w‖ ^ 2 := by positivity
      linarith
    have e1 : oForm B X Z w w Dw Dw + (C : ℂ) * ⟪w, w⟫_ℂ =
        (1 / 2 : ℂ) * ∑ i, (⟪(p i : ℂ) • w - Dw i, (p i : ℂ) • B g - X i g⟫_ℂ
          - ⟪Dw i, B (E j i - (p i : ℂ) • g)⟫_ℂ + ⟪w, X i (E j i - (p i : ℂ) • g)⟫_ℂ) := by
      have hw' := hw w Dw hDw'
      have hD' (i : σ) : D i = Dw i + E j i := by rw [hDw, Pi.sub_apply, sub_add_cancel]
      have hA' : A j (S g) = w + g := by rw [hwdef, sub_add_cancel]
      have hSg := congrArg (fun x => ⟪w, x⟫_ℂ) (hS g)
      simp only [hA', hD', oForm, map_add, inner_add_right, inner_sub_right,
        inner_smul_right, inner_sum] at hw' hSg
      rw [hSg] at hw'
      simp only [oForm, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, map_sub, map_smul]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, mul_add,
        Finset.mul_sum] at hw' ⊢
      have t1 : ∑ i, (1 / 2 : ℂ) * ((p i : ℂ) * ((p i : ℂ) * ⟪w, B g⟫_ℂ)) =
          ∑ i, (1 / 2 : ℂ) * ((p i : ℂ) ^ 2 * ⟪w, B g⟫_ℂ) :=
        Finset.sum_congr rfl fun i _ => by ring
      have t2 : ∑ i, (p i : ℂ) * ⟪w, X i g⟫_ℂ = 2 * ∑ i, (1 / 2 : ℂ) * ((p i : ℂ) * ⟪w, X i g⟫_ℂ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [t1]
      rw [t2] at hw'
      linear_combination hw'
    have e2 : c * N ^ 2 ≤ 3 * n * δ * N := by
      have b0 := hcoer j w Dw hDw'
      rw [← hNsq] at b0
      have b1 : (oForm B X Z w w Dw Dw).re + C * ‖w‖ ^ 2 =
          (oForm B X Z w w Dw Dw + (C : ℂ) * ⟪w, w⟫_ℂ).re := by
        rw [Complex.add_re, inner_self_eq_norm_sq_to_K]
        congr 1
        change _ = ((C : ℂ) * ((‖w‖ : ℝ) : ℂ) ^ 2).re
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [b1, e1] at b0
      refine b0.trans ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul]
      have b2 (i : σ) : ‖⟪(p i : ℂ) • w - Dw i, (p i : ℂ) • B g - X i g⟫_ℂ
          - ⟪Dw i, B (E j i - (p i : ℂ) • g)⟫_ℂ + ⟪w, X i (E j i - (p i : ℂ) • g)⟫_ℂ‖ ≤
          3 * δ * N := by
        have c1 := a1 i w Dw N hDw' hwN (hDN i)
        have c2 : ‖⟪Dw i, B (E j i - (p i : ℂ) • g)⟫_ℂ‖ ≤ N * (K * (δ / K)) :=
          (norm_inner_le_norm _ _).trans (mul_le_mul (hDN i)
            ((B.le_of_opNorm_le hBK _).trans (mul_le_mul_of_nonneg_left (a2 i) hK0.le))
            (norm_nonneg _) hN0)
        have c3 : ‖⟪w, X i (E j i - (p i : ℂ) • g)⟫_ℂ‖ ≤ N * (K * (δ / K)) :=
          (norm_inner_le_norm _ _).trans (mul_le_mul hwN
            (((X i).le_of_opNorm_le (hXK i) _).trans (mul_le_mul_of_nonneg_left (a2 i) hK0.le))
            (norm_nonneg _) hN0)
        rw [mul_div_cancel₀ _ hK0.ne'] at c2 c3
        refine (norm_add_le _ _).trans ?_
        have := norm_sub_le ⟪(p i : ℂ) • w - Dw i, (p i : ℂ) • B g - X i g⟫_ℂ
          ⟪Dw i, B (E j i - (p i : ℂ) • g)⟫_ℂ
        linarith
      have b3 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => b2 i)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b3
      have b4 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
      have b5 : (Fintype.card σ : ℝ) * (3 * δ * N) ≤ 3 * n * δ * N := by
        have : (Fintype.card σ : ℝ) ≤ n := by rw [hn]; linarith
        calc _ = (Fintype.card σ : ℝ) * (3 * δ * N) := rfl
          _ ≤ n * (3 * δ * N) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by ring
      exact (mul_le_mul b4 (b3.trans b5) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have e3 : N < ε := by
      by_contra hcon
      push Not at hcon
      have hNp : 0 < N := hε.trans_le hcon
      have f1 : c * N ≤ 3 * n * δ := by
        refine le_of_mul_le_mul_right ?_ hNp
        calc c * N * N = c * N ^ 2 := by ring
          _ ≤ _ := e2
      have f2 : 3 * n * δ = 3 / 4 * (c * ε) := by rw [hδ]; field_simp
      have f3 : c * ε ≤ c * N := mul_le_mul_of_nonneg_left hcon hc.le
      have f4 : 0 < c * ε := by positivity
      linarith
    rw [dist_zero_right, norm_norm]
    exact hwN.trans_lt e3
  -- extension by uniform boundedness
  rw [Metric.tendsto_atTop]
  intro ε hε
  set MT := ‖T‖ + 1
  have hMT : 0 < MT := by positivity
  obtain ⟨y, hy, g, hg, rfl⟩ := Metric.dense_iff.1 hdense h (ε / (4 * MT)) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm] at hy
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (key g hg)) (ε / 4) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have h1 := hN j hj
  rw [dist_eq_norm] at h1 ⊢
  have h2 : A j h - T h = A j (h - S g) + (A j (S g) - g) + T (S g - h) := by
    rw [map_sub, map_sub, hTS]; abel
  have hs : ε / (4 * MT) ≤ ε / 4 := by
    refine div_le_div_of_nonneg_left hε.le (by norm_num) ?_
    have : 1 ≤ MT := le_add_of_nonneg_left (norm_nonneg _)
    linarith
  have h3 : ‖A j (h - S g)‖ ≤ ε / 4 := by
    refine ((A j).le_of_opNorm_le (hA j) _).trans ?_
    rw [one_mul, norm_sub_rev]; exact hy.le.trans hs
  have h4 : ‖T (S g - h)‖ ≤ ε / 4 := by
    refine (T.le_of_opNorm_le (le_add_of_nonneg_right zero_le_one : ‖T‖ ≤ MT) _).trans ?_
    refine (mul_le_mul_of_nonneg_left hy.le hMT.le).trans_eq ?_
    field_simp
  rw [h2]
  refine (norm_add₃_le).trans_lt ?_
  linarith

end Resolvent

end NYMomentum.I

end
