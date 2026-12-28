module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import NYMomentum.Defs.PartialD
public import NYMomentum.Lib.G.Analytic

/-!
# Derivatives and integration by parts on the configuration space

`dT j i f` is the derivative of `f` in the `i`-th coordinate of particle `j`, defined on the torus.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} {n N M : ℕ}

/-- The translation by `t` of the `i`-th coordinate of particle `j`. -/
@[expose] noncomputable def dirT (j : Fin n) (i : Fin d) (t : ℝ) : Config d L n :=
  Pi.single j (Pi.single i (t : AddCircle L))

/-- The derivative in the `i`-th coordinate of particle `j`. -/
@[expose] noncomputable def dT (j : Fin n) (i : Fin d) (f : Config d L n → ℂ) (X : Config d L n) : ℂ :=
  deriv (fun t : ℝ => f (X + dirT j i t)) 0

/-- The unit vector of the `i`-th coordinate of particle `j`. -/
abbrev uvec (j : Fin n) (i : Fin d) : Fin n → Fin d → ℝ := Pi.single j (Pi.single i 1)

theorem dirT_zero (j : Fin n) (i : Fin d) : (dirT j i 0 : Config d L n) = 0 := by
  simp [dirT]

theorem dirT_add (j : Fin n) (i : Fin d) (s t : ℝ) :
    (dirT j i (s + t) : Config d L n) = dirT j i s + dirT j i t := by
  simp [dirT, Pi.single_add]

theorem continuous_dirT (j : Fin n) (i : Fin d) : Continuous (dirT j i : ℝ → Config d L n) := by
  refine (continuous_single j).comp ((continuous_single i).comp ?_)
  exact AddCircle.continuous_mk' L

theorem cover_add_smul (j : Fin n) (i : Fin d) (x : Fin n → Fin d → ℝ) (t : ℝ) :
    D.cover d L n (x + t • uvec j i) = D.cover d L n x + dirT j i t := by
  funext k l
  simp only [D.cover, dirT, uvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k = j
  · subst hk
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  · simp [hk]

/-- `dT` corresponds to the directional derivative of the lift. -/
theorem lift_dT (j : Fin n) (i : Fin d) (f : Config d L n → ℂ) :
    lift (dT j i f) = partialD j i (lift f) := by
  funext x
  change deriv (fun t : ℝ => f (D.cover d L n x + dirT j i t)) 0 = deriv (fun t : ℝ => f _) 0
  congr 1
  funext t
  rw [← cover_add_smul]
  rfl

/-- `dT` corresponds to the derivative of the lift. -/
theorem lift_dT_apply {f : Config d L n → ℂ} (hf : f ∈ Test d L n) (j : Fin n) (i : Fin d)
    (x : Fin n → Fin d → ℝ) :
    lift (dT j i f) x = fderiv ℝ (lift f) x (uvec j i) := by
  rw [lift_dT]
  exact ((mem_test_iff.1 hf).differentiable (by simp) x).lineDeriv_eq_fderiv

/-- Derivatives of test functions are test functions. -/
theorem dT_mem_test {f : Config d L n → ℂ} (hf : f ∈ Test d L n) (j : Fin n) (i : Fin d) :
    dT j i f ∈ Test d L n := by
  rw [mem_test_iff, funext (lift_dT_apply hf j i)]
  exact ((mem_test_iff.1 hf).fderiv_right (by simp)).clm_apply contDiff_const

/-- Derivatives of analytic functions are analytic. -/
theorem isAnalytic_dT {f : Config d L n → ℂ} (hf : IsAnalytic f) (j : Fin n) (i : Fin d) :
    IsAnalytic (dT j i f) := by
  unfold IsAnalytic
  rw [funext (lift_dT_apply (an_mem_test hf) j i)]
  exact (ContinuousLinearMap.apply ℝ ℂ (uvec j i)).comp_analyticOnNhd (AnalyticOnNhd.fderiv hf)

/-- The derivative along a coordinate translation. -/
theorem hasDerivAt_dT {f : Config d L n → ℂ} (hf : f ∈ Test d L n) (j : Fin n) (i : Fin d)
    (X : Config d L n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (X + dirT j i s)) (dT j i f (X + dirT j i t)) t := by
  obtain ⟨x, rfl⟩ := (D.isOpenQuotientMap_cover d L n).surjective X
  have h1 : (fun s : ℝ => f (D.cover d L n x + dirT j i s)) =
      lift f ∘ fun s : ℝ => x + s • uvec j i := by
    funext s
    rw [← cover_add_smul]
    rfl
  have h2 : dT j i f (D.cover d L n x + dirT j i t) =
      fderiv ℝ (lift f) (x + t • uvec j i) (uvec j i) := by
    rw [← lift_dT_apply hf, ← cover_add_smul]
    rfl
  rw [h1, h2]
  have h3 : HasDerivAt (fun s : ℝ => x + s • uvec j i)
      (uvec j i) t := by
    simpa using ((hasDerivAt_id t).smul_const (uvec j i)).const_add x
  exact (((mem_test_iff.1 hf).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t h3

/-- The derivative at the base point. -/
theorem hasDerivAt_dT_zero {f : Config d L n → ℂ} (hf : f ∈ Test d L n) (j : Fin n) (i : Fin d)
    (X : Config d L n) : HasDerivAt (fun s : ℝ => f (X + dirT j i s)) (dT j i f X) 0 := by
  simpa [dirT_zero] using hasDerivAt_dT hf j i X 0

/-- Product rule. -/
theorem dT_mul {f g : Config d L n → ℂ} (hf : f ∈ Test d L n) (hg : g ∈ Test d L n)
    (j : Fin n) (i : Fin d) : dT j i (f * g) = dT j i f * g + f * dT j i g := by
  funext X
  have h := ((hasDerivAt_dT_zero hf j i X).mul (hasDerivAt_dT_zero hg j i X)).deriv
  simp only [dirT_zero, add_zero] at h
  exact h

/-- The derivative of a sum. -/
theorem dT_add {f g : Config d L n → ℂ} (hf : f ∈ Test d L n) (hg : g ∈ Test d L n)
    (j : Fin n) (i : Fin d) : dT j i (f + g) = dT j i f + dT j i g := by
  funext X
  exact ((hasDerivAt_dT_zero hf j i X).add (hasDerivAt_dT_zero hg j i X)).deriv

/-- The derivative of a scalar multiple. -/
theorem dT_smul (c : ℂ) {f : Config d L n → ℂ} (hf : f ∈ Test d L n)
    (j : Fin n) (i : Fin d) : dT j i (c • f) = c • dT j i f := by
  funext X
  exact ((hasDerivAt_dT_zero hf j i X).const_smul c).deriv

/-- The derivative of the complex conjugate. -/
theorem dT_conj {f : Config d L n → ℂ} (hf : f ∈ Test d L n) (j : Fin n) (i : Fin d) :
    dT j i (fun X => conj (f X)) = fun X => conj (dT j i f X) := by
  funext X
  exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_dT_zero hf j i X)).deriv

/-- Plane waves are eigenfunctions of the derivatives. -/
theorem dT_planeWave (K : Fin n → Mode d) (j : Fin n) (i : Fin d) :
    dT j i (planeWave L K) = fun X =>
      Complex.I * ((momentum L (K j)).ofLp i : ℂ) * planeWave L K X := by
  funext X
  obtain ⟨x, rfl⟩ := (D.isOpenQuotientMap_cover d L n).surjective X
  have h1 : (fun s : ℝ => planeWave L K (D.cover d L n x + dirT j i s)) = fun s : ℝ =>
      planeWave L K (D.cover d L n x) *
        Complex.exp (Complex.I * ((momentum L (K j)).ofLp i : ℂ) * (s : ℂ)) := by
    funext s
    rw [← cover_add_smul, D.planeWave_cover, D.planeWave_cover, mul_assoc, ← Complex.exp_add]
    congr 2
    have h2 : ∀ k l, ((x + s • uvec j i) k l : ℂ) =
        (x k l : ℂ) + if k = j then (if l = i then (s : ℂ) else 0) else 0 := by
      intro k l
      by_cases hk : k = j
      · subst hk
        by_cases hl : l = i
        · subst hl; simp
        · simp [hl]
      · simp [hk]
    simp only [h2, mul_add, Finset.sum_add_distrib]
    simp
  have h3 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((momentum L (K j)).ofLp i : ℂ) *
      (s : ℂ))) (Complex.I * ((momentum L (K j)).ofLp i : ℂ)) 0 := by
    have h4 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
      (Complex.I * ((momentum L (K j)).ofLp i : ℂ))).cexp
    simpa using h4
  unfold dT
  rw [h1, (h3.const_mul _).deriv]
  ring

variable [Fact (0 < L)]

/-- Differentiation under the integral along a continuous family of base points. -/
theorem hasDerivAt_integral_shift {Φ : Config d L N → ℂ} (hΦ : Φ ∈ Test d L N) (j : Fin N)
    (i : Fin d) {Z : Config d L M → Config d L N} (hZ : Continuous Z) :
    HasDerivAt (fun t : ℝ => ∫ Y, Φ (Z Y + dirT j i t)) (∫ Y, dT j i Φ (Z Y)) 0 := by
  have hc := continuous_of_mem_test hΦ
  have hc' := continuous_of_mem_test (dT_mem_test hΦ j i)
  obtain ⟨C, hC⟩ := (isCompact_range hc'.norm).bddAbove
  have h1 : ∀ t : ℝ, Continuous fun Y => Φ (Z Y + dirT j i t) :=
    fun t => hc.comp (hZ.add continuous_const)
  have h2 : ∀ t : ℝ, Continuous fun Y => dT j i Φ (Z Y + dirT j i t) :=
    fun t => hc'.comp (hZ.add continuous_const)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Config d L M)))
    (F := fun (t : ℝ) Y => Φ (Z Y + dirT j i t)) (F' := fun (t : ℝ) Y => dT j i Φ (Z Y + dirT j i t))
    (x₀ := 0) (s := Set.univ) (bound := fun _ => C) univ_mem
    (Eventually.of_forall fun t => (h1 t).aestronglyMeasurable)
    (integrable_of_continuous (h1 0)) (h2 0).aestronglyMeasurable
    (Eventually.of_forall fun Y t _ => hC ⟨_, rfl⟩) (integrable_const _)
    (Eventually.of_forall fun Y t _ => hasDerivAt_dT hΦ j i (Z Y) t)
  simpa [dirT_zero] using h.2

/-- The integral of a derivative vanishes. -/
theorem integral_dT {f : Config d L n → ℂ} (hf : f ∈ Test d L n) (j : Fin n) (i : Fin d) :
    ∫ X, dT j i f X = 0 := by
  have h1 := hasDerivAt_integral_shift hf j i (continuous_id (X := Config d L n))
  have h2 : (fun t : ℝ => ∫ Y : Config d L n, f (id Y + dirT j i t)) = fun _ => ∫ Y, f Y :=
    funext fun t => integral_add_right_eq_self f (dirT j i t)
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- Integration by parts. -/
theorem integral_mul_dT {f g : Config d L n → ℂ} (hf : f ∈ Test d L n) (hg : g ∈ Test d L n)
    (j : Fin n) (i : Fin d) : ∫ X, f X * dT j i g X = -∫ X, dT j i f X * g X := by
  have h := integral_dT (mul_mem_test' hf hg) j i
  rw [dT_mul hf hg] at h
  have h1 := integrable_of_continuous
    ((continuous_of_mem_test (dT_mem_test hf j i)).mul (continuous_of_mem_test hg))
  have h2 := integrable_of_continuous
    ((continuous_of_mem_test hf).mul (continuous_of_mem_test (dT_mem_test hg j i)))
  have h3 := integral_add h1 h2
  exact eq_neg_of_add_eq_zero_right (h3.symm.trans h)

/-- Derivatives commute with the integration over unused particles. -/
theorem dT_push {ι : Fin n → Fin N} (hι : Function.Injective ι) {Φ : Config d L N → ℂ}
    (hΦ : Φ ∈ Test d L N) (k : Fin n) (i : Fin d) :
    dT k i (push ι Φ) = push ι (dT (ι k) i Φ) := by
  funext X
  have hs : ∀ (t : ℝ) (Y : Config d L N), (Function.extend ι (X + dirT k i t) Y : Config d L N) =
      Function.extend ι X Y + dirT (ι k) i t := by
    intro t Y
    funext l
    by_cases h : ∃ a, ι a = l
    · obtain ⟨a, rfl⟩ := h
      simp only [Pi.add_apply, hι.extend_apply, dirT]
      by_cases ha : a = k
      · subst ha; simp
      · simp [ha, hι.ne ha]
    · have hl : l ≠ ι k := fun hl => h ⟨k, hl.symm⟩
      simp [Function.extend_apply' _ _ _ h, dirT, hl]
  have hZ : Continuous fun Y : Config d L N => (Function.extend ι X Y : Config d L N) :=
    (continuous_glue (d := d) (L := L) ι).comp (Continuous.prodMk_right X)
  unfold dT push
  simp only [hs]
  exact ((hasDerivAt_integral_shift hΦ (ι k) i hZ).const_mul _).deriv

end NYMomentum.G

end
