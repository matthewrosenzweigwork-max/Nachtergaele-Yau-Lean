module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import NYMomentum.Defs.Space
public import NYMomentum.Lib.F.HolGrowth

/-!
# Multiplication by characters cut off to a ball of momenta

With `ξ = p/2π`, the translation of a test function multiplies its symbol by a character. After the cutoff `|ξ| ≤ N` the character
`EN N z = e^{2πi ξ·z}` is an entire function of `z ∈ ℂ^d` with values in `C({|ξ| ≤ N})`. `cut N u φ = 1_{|ξ| ≤ N} φ u` in `L²(dξ)`.
This replaces the explicit kernels in tex 1730-1737 and 1784-1812.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.F

variable {d : ℕ}

/-- `L²(dξ)`, `ξ = p/2π` -/
abbrev Sym (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))

/-- the ball `|ξ| ≤ N` -/
abbrev KB (d : ℕ) (N : ℝ) : Set (Space d) := closedBall 0 N

instance (N : ℝ) : CompactSpace (KB d N) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 N)

/-- `ξ ↦ 2πi ξ_j` on the ball -/
def coordK (N : ℝ) (j : Fin d) : C(KB d N, ℂ) :=
  ⟨fun ξ => 2 * Real.pi * Complex.I * ((ξ : Space d) j : ℂ), by fun_prop⟩

/-- the exponent `2πi ξ·z` -/
def linK (N : ℝ) (z : EuclideanSpace ℂ (Fin d)) : C(KB d N, ℂ) := ∑ j, z j • coordK N j

/-- the character `ξ ↦ e^{2πi ξ·z}` on the ball, `z ∈ ℂ^d` -/
def EN (N : ℝ) (z : EuclideanSpace ℂ (Fin d)) : C(KB d N, ℂ) := NormedSpace.exp (linK N z)

/-- the character `e^{2πi ξ·x}` for real `x` -/
def chr (x ξ : Space d) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℝ))

theorem norm_chr (x ξ : Space d) : ‖chr x ξ‖ = 1 := by
  have : 2 * Real.pi * Complex.I * ((⟪ξ, x⟫_ℝ : ℝ) : ℂ) = ((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [chr, this, Complex.norm_exp_ofReal_mul_I]

theorem continuous_chr (x : Space d) : Continuous (chr x) := by unfold chr; fun_prop

theorem conj_chr (x ξ : Space d) : conj (chr x ξ) = chr (-x) ξ := by
  have h2 : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofReal 2
  simp only [chr, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, inner_neg_right, h2]
  push_cast; ring_nf

theorem chr_add (x y ξ : Space d) : chr (x + y) ξ = chr x ξ * chr y ξ := by
  rw [chr, chr, chr, ← Complex.exp_add, inner_add_right]; push_cast; ring_nf

theorem EN_apply (N : ℝ) (z : EuclideanSpace ℂ (Fin d)) (ξ : KB d N) :
    EN N z ξ = Complex.exp (2 * Real.pi * Complex.I * ∑ j, ((ξ : Space d) j : ℂ) * z j) := by
  let ev : C(KB d N, ℂ) →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) ξ).comp (FunLike.coeRingHom C(KB d N, ℂ))
  have hev : Continuous ev := continuous_eval_const ξ
  have h1 : ev (NormedSpace.exp (linK N z)) = NormedSpace.exp (ev (linK N z)) := by
    exact NormedSpace.map_exp ev hev _
  have h2 : ev (linK N z) = 2 * Real.pi * Complex.I * ∑ j, ((ξ : Space d) j : ℂ) * z j := by
    change (linK N z) ξ = _
    rw [linK, sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_apply, coordK, ContinuousMap.coe_mk, smul_eq_mul]; ring
  change ev (NormedSpace.exp (linK N z)) = _
  rw [h1, h2, Complex.exp_eq_exp_ℂ]

theorem EN_realPt (N : ℝ) (x : Space d) (ξ : KB d N) : EN N (realPt x) ξ = chr x ξ := by
  rw [EN_apply, chr]
  congr 2
  rw [PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

theorem EN_add (N : ℝ) (z w : EuclideanSpace ℂ (Fin d)) : EN N (z + w) = EN N z * EN N w := by
  ext ξ
  rw [mul_apply, EN_apply, EN_apply, EN_apply, ← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  simp only [PiLp.add_apply, mul_add]

theorem differentiable_linK (N : ℝ) : Differentiable ℂ (linK (d := d) N) := by
  unfold linK
  exact Differentiable.fun_sum fun j _ => (EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.smul_const _

theorem differentiable_EN (N : ℝ) : Differentiable ℂ (EN (d := d) N) := fun z =>
  ((NormedSpace.exp_analytic (𝕂 := ℂ) (linK N z)).differentiableAt).comp z (differentiable_linK N z)

/-- growth of the character on the ball -/
theorem norm_EN_le {N : ℝ} (hN : 0 ≤ N) (z : EuclideanSpace ℂ (Fin d)) :
    ‖EN N z‖ ≤ Real.exp (2 * Real.pi * d * ‖z‖ * N) := by
  refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).2 fun ξ => ?_
  rw [EN_apply]
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  have h1 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  have hξ : ‖(ξ : Space d)‖ ≤ N := mem_closedBall_zero_iff.1 ξ.2
  rw [norm_mul, h1]
  calc 2 * Real.pi * ‖∑ j, ((ξ : Space d) j : ℂ) * z j‖ ≤ 2 * Real.pi * ∑ _j : Fin d, N * ‖z‖ := by
        gcongr
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_mul, Complex.norm_real]
        gcongr
        · exact (PiLp.norm_apply_le _ j).trans hξ
        · exact PiLp.norm_apply_le _ j
    _ = _ := by simp; ring

/-- extension by zero of a function on the ball -/
def extK (N : ℝ) (φ : C(KB d N, ℂ)) : Space d → ℂ := Function.extend Subtype.val φ 0

theorem extK_of_mem {N : ℝ} (φ : C(KB d N, ℂ)) {ξ : Space d} (h : ξ ∈ KB d N) : extK N φ ξ = φ ⟨ξ, h⟩ :=
  Subtype.val_injective.extend_apply φ 0 ⟨ξ, h⟩

theorem extK_of_notMem {N : ℝ} (φ : C(KB d N, ℂ)) {ξ : Space d} (h : ξ ∉ KB d N) : extK N φ ξ = 0 :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => h (ha ▸ a.2)

theorem norm_extK_le {N : ℝ} (φ : C(KB d N, ℂ)) (ξ : Space d) : ‖extK N φ ξ‖ ≤ ‖φ‖ := by
  by_cases h : ξ ∈ KB d N
  · rw [extK_of_mem φ h]; exact φ.norm_coe_le_norm _
  · rw [extK_of_notMem φ h, norm_zero]; exact norm_nonneg _

theorem measurable_extK {N : ℝ} (φ : C(KB d N, ℂ)) : Measurable (extK N φ) :=
  (MeasurableEmbedding.subtypeVal isClosed_closedBall.measurableSet).measurable_extend φ.continuous.measurable
    measurable_zero

theorem extK_EN_realPt (N : ℝ) (x : Space d) : extK N (EN N (realPt x)) = (KB d N).indicator (chr x) := by
  funext ξ
  by_cases h : ξ ∈ KB d N
  · rw [extK_of_mem _ h, EN_realPt, Set.indicator_of_mem h]
  · rw [extK_of_notMem _ h, Set.indicator_of_notMem h]

theorem memLp_extK_mul {N : ℝ} (u : Sym d) (φ : C(KB d N, ℂ)) :
    MemLp (fun ξ => extK N φ ξ * u ξ) 2 (volume : Measure (Space d)) := by
  refine (Lp.memLp u).of_le_mul (c := ‖φ‖)
    ((measurable_extK φ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul]
  gcongr
  exact norm_extK_le φ ξ

/-- `φ ↦ 1_{|ξ| ≤ N} φ u` as a bounded operator `C({|ξ| ≤ N}) → L²(dξ)` -/
def cut (N : ℝ) (u : Sym d) : C(KB d N, ℂ) →L[ℂ] Sym d :=
  LinearMap.mkContinuous
    { toFun := fun φ => (memLp_extK_mul u φ).toLp _
      map_add' := fun φ ψ => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ξ => ?_)
        simp only [Pi.add_apply]
        by_cases h : ξ ∈ KB d N
        · simp only [extK_of_mem _ h, add_apply]; ring
        · simp only [extK_of_notMem _ h]; ring
      map_smul' := fun c φ => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ξ => ?_)
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        by_cases h : ξ ∈ KB d N
        · simp only [extK_of_mem _ h, smul_apply, smul_eq_mul]; ring
        · simp only [extK_of_notMem _ h]; ring }
    ‖u‖ fun φ => by
      rw [mul_comm]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      refine (MemLp.coeFn_toLp (memLp_extK_mul u φ)).mono fun ξ hξ => ?_
      refine (congrArg norm hξ).trans_le ?_
      rw [norm_mul]
      gcongr
      exact norm_extK_le φ ξ

theorem coeFn_cut (N : ℝ) (u : Sym d) (φ : C(KB d N, ℂ)) :
    (cut N u φ : Space d → ℂ) =ᵐ[volume] fun ξ => extK N φ ξ * u ξ :=
  MemLp.coeFn_toLp (memLp_extK_mul u φ)

theorem norm_cut_le (N : ℝ) (u : Sym d) : ‖cut N u‖ ≤ ‖u‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- successive multiplications -/
theorem cut_cut (N : ℝ) (u : Sym d) (φ ψ : C(KB d N, ℂ)) : cut N (cut N u φ) ψ = cut N u (φ * ψ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cut N (cut N u φ) ψ, coeFn_cut N u φ, coeFn_cut N u (φ * ψ)] with ξ h1 h2 h3
  rw [h1, h2, h3]
  by_cases h : ξ ∈ KB d N
  · simp only [extK_of_mem _ h, mul_apply]; ring
  · simp only [extK_of_notMem _ h]; ring

/-- The families `L (1_{|ξ| ≤ N} e^{2πi ξ·ℓ(z)} u_i)` have exponential growth. -/
theorem hgrow_cut {D : ℕ} {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i)
    {u : ι → Sym d} {C : ℝ} (hC : 0 ≤ C) (hu : ∀ i, ‖u i‖ ≤ C * Real.exp (C * n i))
    (ℓ : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin d)) (L : Sym d →L[ℂ] V) :
    HGrow n fun i z => L (cut (n i) (u i) (EN (n i) (ℓ z))) := by
  refine HGrow.clm hn ⟨fun i => ?_, fun K hK => ?_⟩ L
  · exact (cut (n i) (u i)).differentiable.comp ((differentiable_EN (n i)).comp ℓ.differentiable)
  · obtain ⟨B, hB⟩ := (hK.image ℓ.continuous).isBounded.exists_norm_le
    refine ⟨C + 2 * Real.pi * d * |B|, by positivity, fun i z hz => ?_⟩
    have h1 : ‖ℓ z‖ ≤ |B| := (hB _ ⟨z, hz, rfl⟩).trans (le_abs_self B)
    have := hn i
    calc ‖cut (n i) (u i) (EN (n i) (ℓ z))‖ ≤ (C * Real.exp (C * n i)) * Real.exp (2 * Real.pi * d * |B| * n i) := by
          refine ((cut (n i) (u i)).le_opNorm _).trans ?_
          refine mul_le_mul ((norm_cut_le _ _).trans (hu i)) ((norm_EN_le this _).trans ?_) (norm_nonneg _) (by positivity)
          gcongr
      _ = C * Real.exp ((C + 2 * Real.pi * d * |B|) * n i) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

/-- `1_{|ξ| ≤ N}` in `L²(dξ)` -/
def oneN (d : ℕ) (N : ℝ) : Sym d :=
  indicatorConstLp 2 (s := KB d N) isClosed_closedBall.measurableSet measure_closedBall_lt_top.ne (1 : ℂ)

/-- the symbol `1_{|ξ| ≤ N} e^{2πi ξ·x}` of the cut-off field at `x ∈ ℝ^d` -/
def wave (N : ℝ) (x : Space d) : Sym d := cut N (oneN d N) (EN N (realPt x))

theorem coeFn_wave (N : ℝ) (x : Space d) : (wave N x : Space d → ℂ) =ᵐ[volume] (KB d N).indicator (chr x) := by
  have h2 := indicatorConstLp_coeFn (p := 2) (s := KB d N) (hs := isClosed_closedBall.measurableSet)
    (hμs := (measure_closedBall_lt_top (μ := volume) (x := (0 : Space d)) (r := N)).ne) (c := (1 : ℂ))
  filter_upwards [coeFn_cut N (oneN d N) (EN N (realPt x)), h2] with ξ h1 h2
  rw [wave, h1, extK_EN_realPt, oneN, h2]
  by_cases h : ξ ∈ KB d N
  · simp only [Set.indicator_of_mem h, mul_one]
  · simp only [Set.indicator_of_notMem h, mul_zero]

theorem continuous_wave (N : ℝ) : Continuous (wave (d := d) N) :=
  (cut N (oneN d N)).continuous.comp ((differentiable_EN N).continuous.comp NYMomentum.D.continuous_realPt)

theorem norm_wave_le (N : ℝ) (x : Space d) : ‖wave N x‖ ≤ ‖oneN d N‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  have h2 := indicatorConstLp_coeFn (p := 2) (s := KB d N) (hs := isClosed_closedBall.measurableSet)
    (hμs := (measure_closedBall_lt_top (μ := volume) (x := (0 : Space d)) (r := N)).ne) (c := (1 : ℂ))
  filter_upwards [coeFn_wave N x, h2] with ξ h1 h2
  rw [h1, oneN, h2]
  by_cases h : ξ ∈ KB d N
  · simp only [Set.indicator_of_mem h, norm_chr, norm_one, le_refl]
  · simp only [Set.indicator_of_notMem h, le_refl]

/-- the norm of `1_{|ξ| ≤ N}` grows polynomially, hence slower than any exponential -/
theorem norm_oneN_le (d : ℕ) {c : ℝ} (hc : 0 < c) : ∃ A > 0, ∀ N : ℝ, 0 ≤ N → 1 + ‖oneN d N‖ ≤ A * Real.exp (c * N) := by
  obtain ⟨A, hA, h⟩ := NYMomentum.D.exists_one_add_rpow_le_exp (a := (d : ℝ)) (Nat.cast_nonneg d) hc
  set v : ℝ := (volume : Measure (Space d)).real (closedBall 0 1) with hv
  -- `‖1_{|ξ| ≤ N}‖² = N^d v`
  have hnorm : ∀ N : ℝ, 0 ≤ N → ‖oneN d N‖ ≤ (1 + v) * (1 + N) ^ (d : ℝ) := by
    intro N hN
    have h1 : ‖oneN d N‖ = Real.sqrt (N ^ d * v) := by
      rw [oneN, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul, Real.sqrt_eq_rpow]
      have h2 : (volume : Measure (Space d)).real (closedBall 0 N) = N ^ d * v := by
        rw [measureReal_def, Measure.addHaar_closedBall' volume (0 : Space d) hN, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), hv, measureReal_def, finrank_euclideanSpace, Fintype.card_fin]
      rw [h2]; simp
    have hv0 : 0 ≤ v := measureReal_nonneg
    have h3 : N ^ d * v ≤ ((1 + v) * (1 + N) ^ d) ^ 2 := by
      have h4 : (1 : ℝ) ≤ (1 + N) ^ d := one_le_pow₀ (by linarith)
      have h5 : N ^ d ≤ (1 + N) ^ d := by gcongr; linarith
      have h6 : v ≤ (1 + v) ^ 2 := by nlinarith
      calc N ^ d * v ≤ (1 + N) ^ d * (1 + v) ^ 2 := by gcongr
        _ ≤ (1 + N) ^ d * (1 + N) ^ d * (1 + v) ^ 2 := by
          gcongr; exact le_mul_of_one_le_left (by positivity) h4
        _ = _ := by ring
    rw [h1, Real.rpow_natCast]
    exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
  have hv0 : 0 ≤ v := measureReal_nonneg
  rcases Nat.eq_zero_or_pos d with hd | hd
  · refine ⟨2 + v, by positivity, fun N hN => ?_⟩
    have h1 := hnorm N hN
    subst hd
    simp only [Nat.cast_zero, Real.rpow_zero, mul_one] at h1
    have h2 : (1 : ℝ) ≤ Real.exp (c * N) := Real.one_le_exp (by positivity)
    nlinarith
  · refine ⟨(1 + v) * A + A, by positivity, fun N hN => ?_⟩
    have h1 := hnorm N hN
    have h2 := h N hN
    have h3 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h4 : (1 + N) ^ (d : ℝ) ≤ A * Real.exp (c * N) := by
      have : 0 ≤ (1 + N) ^ (d : ℝ) := by positivity
      nlinarith
    have h5 : 1 ≤ A * Real.exp (c * N) := by
      have : 0 ≤ (d : ℝ) * (1 + N) ^ (d : ℝ) := by positivity
      linarith
    calc 1 + ‖oneN d N‖ ≤ A * Real.exp (c * N) + (1 + v) * (A * Real.exp (c * N)) := by
          refine add_le_add h5 (h1.trans ?_); gcongr
      _ = _ := by ring

end NYMomentum.F

end
