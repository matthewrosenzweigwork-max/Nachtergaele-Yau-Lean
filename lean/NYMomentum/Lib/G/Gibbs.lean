module

public import NYMomentum.Defs.AssumptionI
public import NYMomentum.Defs.DensityMatrixGaussian
public import NYMomentum.Defs.HomK
public import NYMomentum.Defs.IsCanonical
public import NYMomentum.Defs.IsGrandCanonical
public import NYMomentum.Lib.C.GaussSum
public import NYMomentum.Lib.G.MainI
public import NYMomentum.Support.IsSelfAdjointHomK

/-!
# Gibbs states with a self-adjoint exponent (tex 284-307, 681-698)

The exponential `e^{-A}` is injective and commutes with `e^{-itA}`. Hence each block of a Gibbs state is a
positive multiple of `e^{-A_n}`, and `t:main`(i) applies to the initial data of `c:NY`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.G

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- `e^{-A}` as a spectral integral, applied to a vector. -/
theorem isNegExp_apply (hA : IsSelfAdjoint A) {B : H →L[ℂ] H} (hB : IsNegExp A hA B) (x : H) :
    ∃ hx : x ∈ ((A.spectralPVM hA).spectralIntegral (fun s : ℝ => Complex.exp (-(s : ℂ)))
      (by fun_prop)).domain,
      (A.spectralPVM hA).spectralIntegral (fun s : ℝ => Complex.exp (-(s : ℂ)))
        (by fun_prop) ⟨x, hx⟩ = B x := by
  have h : (x, B x) ∈ (B.toLinearMap.toPMap ⊤).graph :=
    (LinearPMap.mem_graph_iff _).2 ⟨⟨x, trivial⟩, rfl, rfl⟩
  rw [← show _ = _ from hB] at h
  obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 h
  simp only at hy hy'
  subst hy
  exact ⟨y.2, hy'⟩

/-- `e^{-A}` is injective. -/
theorem isNegExp_injective (hA : IsSelfAdjoint A) {B : H →L[ℂ] H} (hB : IsNegExp A hA B) {x : H}
    (h : B x = 0) : x = 0 := by
  obtain ⟨hx, hx'⟩ := isNegExp_apply hA hB x
  rw [h, (A.spectralPVM hA).spectralIntegral_apply_eq_zero_iff] at hx'
  have h1 : (A.spectralPVM hA).diag x = 0 := by
    rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
    exact hx'.mono fun s hs => Complex.exp_ne_zero _ hs
  have h2 := (A.spectralPVM hA).diag_univ x
  rw [h1] at h2
  simpa using h2.symm

/-- `e^{-A}` commutes with the evolution. -/
theorem isNegExp_flow (hA : IsSelfAdjoint A) {B : H →L[ℂ] H} (hB : IsNegExp A hA B) (t : ℝ) (x : H) :
    B (flow hA t x) = flow hA t (B x) := by
  obtain ⟨hx, hx'⟩ := isNegExp_apply hA hB x
  obtain ⟨hy, hy'⟩ := isNegExp_apply hA hB (flow hA t x)
  rw [← hy', ← hx']
  exact (A.spectralPVM hA).spectralIntegral_integral_apply _ _ ⟨x, hx⟩

end Abstract

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The blocks of a grand-canonical state are positive multiples of `e^{-A_n}`. -/
theorem block_grandCanonical {A : SectorOps d L} {hA : ∀ n, IsSelfAdjoint (A n)}
    {Γ : DensityMatrix d L} (h : IsGrandCanonical A hA Γ) (n : ℕ) :
    ∃ (c : ℝ) (B : sector d L n →L[ℂ] sector d L n), 0 < c ∧ IsNegExp (A n) (hA n) B ∧
      block n Γ.op = (c : ℂ) • B := by
  obtain ⟨B, hB, -, hΓ⟩ := h
  have hc : 0 < (∑' n, (B n).positiveTrace).toReal⁻¹ := by
    refine lt_of_le_of_ne (inv_nonneg.2 ENNReal.toReal_nonneg) fun h0 => ?_
    have h1 : Γ.op = 0 := by
      refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun k => ?_)
      rw [hΓ, ← h0, Complex.ofReal_zero, zero_smul]
      rfl
    have h2 := Γ.trace_one
    rw [h1, ContinuousLinearMap.positiveTrace_zero] at h2
    exact zero_ne_one h2
  refine ⟨_, B n, hc, hB n, ContinuousLinearMap.ext fun x => ?_⟩
  rw [block_apply, hΓ, lp.single_apply_self]
  rfl

/-- The block of a canonical state is a positive multiple of `e^{-A_N}`. -/
theorem block_canonical {A : SectorOps d L} {hA : ∀ n, IsSelfAdjoint (A n)}
    {Γ : DensityMatrix d L} {N : ℕ} (h : IsCanonical A hA N Γ) :
    ∃ (c : ℝ) (B : sector d L N →L[ℂ] sector d L N), 0 < c ∧ IsNegExp (A N) (hA N) B ∧
      block N Γ.op = (c : ℂ) • B := by
  obtain ⟨B, hB, -, hΓ⟩ := h
  have hc : 0 < B.positiveTrace.toReal⁻¹ := by
    refine lt_of_le_of_ne (inv_nonneg.2 ENNReal.toReal_nonneg) fun h0 => ?_
    have h1 : Γ.op = 0 := by
      refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun k => ?_)
      by_cases hk : k = N
      · subst hk
        rw [(hΓ Ψ).1, ← h0, Complex.ofReal_zero, zero_smul]
        rfl
      · rw [(hΓ Ψ).2 k hk]
        rfl
    have h2 := Γ.trace_one
    rw [h1, ContinuousLinearMap.positiveTrace_zero] at h2
    exact zero_ne_one h2
  refine ⟨_, B, hc, hB, ContinuousLinearMap.ext fun x => ?_⟩
  rw [block_apply, (hΓ _).1, lp.single_apply_self]
  rfl

/-- A positive multiple of `e^{-A_n}` is nonzero for `d ≥ 1`. -/
theorem smul_negExp_ne_zero (hd : 1 ≤ d) {A : sector d L n →ₗ.[ℂ] sector d L n}
    (hA : IsSelfAdjoint A) {B : sector d L n →L[ℂ] sector d L n} (hB : IsNegExp A hA B) {c : ℝ}
    (hc : 0 < c) : (c : ℂ) • B ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := C.exists_sector_ne_zero hd L n
  intro h
  have h1 := DFunLike.congr_fun h ψ
  rw [smul_apply, zero_apply, smul_eq_zero] at h1
  exact hψ (isNegExp_injective hA hB (h1.resolve_left (by exact_mod_cast hc.ne')))

/-- The homogeneous grand-canonical state (tex 681-698). -/
theorem homogeneous_M_eq_top (W : Interaction d R) (hW : Standing W L) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    (α : Space d) (Γ : DensityMatrix d L)
    (hΓ : IsGrandCanonical (homK W L β μ α) (isSelfAdjoint_homK W L hβ μ α) Γ) {a : ℝ}
    (ha : 0 < a) : Γ.M a = ∞ := by
  by_contra hfin
  obtain ⟨c, B, hc, hB, hblock⟩ := block_grandCanonical hΓ 2
  set hA := isSelfAdjoint_homK W L hβ μ α 2 with hA'
  obtain ⟨κ, b, r, hr, hb⟩ := exists_eigenbasis (isPositive_block (n := 2) Γ.pos)
    (isCompactOperator_block Γ.pos (by rw [Γ.trace_one]; exact ENNReal.one_ne_top))
  obtain ⟨i, hi⟩ := exists_eigenvalue_ne_zero
    (hblock ▸ smul_negExp_ne_zero hW.dim hA hB hc) b r hb
  have hri : 0 < r i := lt_of_le_of_ne (hr i) hi.symm
  have hcomm : ∀ (t : ℝ) (x : sector d L 2),
      block 2 Γ.op (flow hA t x) = flow hA t (block 2 Γ.op x) := by
    intro t x
    rw [hblock, smul_apply, smul_apply, map_smul,
      isNegExp_flow hA hB]
  have h1 : ∀ τ, ENNReal.ofReal (r i) * expNormSq a (flow hA τ (b i) : L2 d L 2) ≤
      ENNReal.ofReal (L ^ d) * Γ.M a := fun τ =>
    moment_le Γ a (V := flow hA (-τ)) (fun x y => by rw [inner_flow, neg_neg])
      (fun φ χ => by
        rw [hcomm, inner_flow, neg_neg, flow_comp, add_neg_cancel, flow_zero, inner_block])
      b r hr hb i
  have h2 : ∫⁻ τ in Set.Icc (0 : ℝ) 1, expNormSq a (flow hA τ (b i) : L2 d L 2) ≠ ∞ := by
    have h3 := lintegral_mono (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) h1
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const] at h3
    have h4 := ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (by simp)) h3
    intro h5
    rw [h5, ENNReal.mul_top (by simpa using hri)] at h4
    exact h4 rfl
  have h3 : b i = 0 := eq_zero_of_lintegral_expNormSq W hW le_rfl (β / 2) (-(β * μ * 2)) (-β • α)
    hβ.ne' (fun K => by
      simp only [inner_smul_left, Finset.sum_sub_distrib, mul_sub, ← Finset.sum_div,
        Fin.sum_univ_two]
      simp
      ring) hA (b i) ha zero_lt_one h2
  have h4 := b.orthonormal.1 i
  rw [h3, norm_zero] at h4
  exact zero_ne_one h4

omit [Fact (0 < L)] in
/-- (e:compare): `e^{a|p|} ≤ e^{a²/(4c)} e^{c|p|²}`. -/
theorem exp_mul_le_gaussian {c : ℝ} (hc : 0 < c) (a x : ℝ) :
    Real.exp (a * x) ≤ Real.exp (a ^ 2 / (4 * c)) * Real.exp (c * x ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h : a ^ 2 / (4 * c) + c * x ^ 2 - a * x = (a - 2 * c * x) ^ 2 / (4 * c) := by
    field_simp
    ring
  have h1 : 0 ≤ (a - 2 * c * x) ^ 2 / (4 * c) := by positivity
  linarith

/-- The Gaussian moment controls the exponential moments. -/
theorem M_le_gaussian (Γ : DensityMatrix d L) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Γ.M a ≤ ENNReal.ofReal (Real.exp (a ^ 2 / (4 * c))) * Γ.gaussian c := by
  rw [DensityMatrix.M, DensityMatrix.gaussian, mul_left_comm,
    ← ENNReal.tsum_mul_left (a := ENNReal.ofReal (Real.exp _))]
  gcongr with k
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
    ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]
  gcongr
  exact exp_mul_le_gaussian hc a _

omit [Fact (0 < L)] in
/-- Assumption I and `L > 2R` give (e:W). -/
theorem standing_of_assumptionI (W : Interaction 3 R) (hI : AssumptionI W) (hL : 2 * R < L) :
    Standing W L := by
  refine ⟨by norm_num, fun h => ?_, hL⟩
  obtain ⟨D⟩ := hI.decomp
  have h1 := D.sum_eq 0
  have h2 := ((D.posDef 1 fun _ => 0).diag_nonneg (i := 0))
  rw [Matrix.of_apply, sub_zero] at h2
  rw [h, Pi.zero_apply] at h1
  linarith [D.pos_zero]

/-- `c:NY`. -/
theorem not_exists_gaussian_bound (W : Interaction 3 R) (hI : AssumptionI W) (hL : 2 * R < L)
    (A : SectorOps 3 L) (hA : ∀ n, IsSelfAdjoint (A n)) (Γ : DensityMatrix 3 L)
    (hΓ : IsGrandCanonical A hA Γ) {T₀ : ℝ} (hT : 0 < T₀) :
    ¬ ∃ c > 0, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 (T₀ * L),
      (Γ.evolve W t).gaussian c ≤ ENNReal.ofReal C := by
  rintro ⟨c, hc, K, hK⟩
  have hW := standing_of_assumptionI (L := L) W hI hL
  obtain ⟨c', B, hc', hB, hblock⟩ := block_grandCanonical hΓ 2
  have h1 := lintegral_M_evolve_eq_top_of_block W hW Γ le_rfl
    (hblock ▸ smul_negExp_ne_zero hW.dim (hA 2) hB hc') one_pos
    (mul_pos hT (Fact.out : 0 < L))
  have h2 : ∫⁻ τ in Set.Icc 0 (T₀ * L), (Γ.evolve W τ).M 1 ≤
      ∫⁻ _ in Set.Icc 0 (T₀ * L), ENNReal.ofReal (Real.exp (1 ^ 2 / (4 * c))) * ENNReal.ofReal K := by
    refine setLIntegral_mono measurable_const fun τ hτ => ?_
    refine (M_le_gaussian _ hc 1).trans ?_
    gcongr
    exact hK τ hτ
  rw [h1, setLIntegral_const, Real.volume_Icc] at h2
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top (top_le_iff.1 h2)

end NYMomentum.G

end
