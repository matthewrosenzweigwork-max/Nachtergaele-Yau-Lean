module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import NYMomentum.Lib.D.Analytic
public import NYMomentum.Lib.C.PlaneWaveBasis
public import NYMomentum.Lib.G.Push

/-!
# Real analytic and smooth functions on the configuration space

Identity theorem on the torus, products, pullbacks along coordinate projections, and the fact that
an `L²` function orthogonal to all smooth functions vanishes.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} {n N : ℕ}

/-- Products of analytic functions are analytic. -/
theorem an_mul {f g : Config d L n → ℂ} (hf : IsAnalytic f)
    (hg : IsAnalytic g) : IsAnalytic (f * g) := AnalyticOnNhd.mul hf hg

/-- Sums of analytic functions are analytic. -/
theorem an_add {f g : Config d L n → ℂ} (hf : IsAnalytic f)
    (hg : IsAnalytic g) : IsAnalytic (f + g) := AnalyticOnNhd.add hf hg

/-- Differences of analytic functions are analytic. -/
theorem an_sub {f g : Config d L n → ℂ} (hf : IsAnalytic f)
    (hg : IsAnalytic g) : IsAnalytic (f - g) := AnalyticOnNhd.sub hf hg

/-- Constants are analytic. -/
theorem isAnalytic_const (c : ℂ) : IsAnalytic (fun _ : Config d L n => c) := analyticOnNhd_const

/-- Scalar multiples of analytic functions are analytic. -/
theorem an_const_smul {f : Config d L n → ℂ} (hf : IsAnalytic f) (c : ℂ) :
    IsAnalytic (c • f) := an_mul (isAnalytic_const c) hf

/-- Finite sums of analytic functions are analytic. -/
theorem isAnalytic_sum {κ : Type*} (s : Finset κ) {f : κ → Config d L n → ℂ}
    (hf : ∀ k ∈ s, IsAnalytic (f k)) : IsAnalytic (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isAnalytic_const 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact an_add (hf a (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- Finite products of analytic functions are analytic. -/
theorem isAnalytic_prod {κ : Type*} (s : Finset κ) {f : κ → Config d L n → ℂ}
    (hf : ∀ k ∈ s, IsAnalytic (f k)) : IsAnalytic (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isAnalytic_const 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact an_mul (hf a (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- The pullback along a coordinate projection is analytic. -/
theorem an_pullback {f : Config d L n → ℂ} (hf : IsAnalytic f)
    (ι : Fin n → Fin N) : IsAnalytic fun Y : Config d L N => f (Y ∘ ι) := by
  let P : (Fin N → Fin d → ℝ) →L[ℝ] (Fin n → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (ι k)
  exact AnalyticOnNhd.comp (g := lift f) (f := P) hf (P.analyticOnNhd _) (Set.mapsTo_univ _ _)

theorem mem_test_iff {f : Config d L n → ℂ} :
    f ∈ Test d L n ↔ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift f) := Iff.rfl

/-- Analytic functions are test functions. -/
theorem an_mem_test {f : Config d L n → ℂ} (hf : IsAnalytic f) :
    f ∈ Test d L n :=
  mem_test_iff.2 <| contDiff_iff_contDiffAt.2 fun x => (hf x (Set.mem_univ x)).contDiffAt

/-- Test functions are continuous. -/
theorem continuous_of_mem_test {f : Config d L n → ℂ} (hf : f ∈ Test d L n) : Continuous f :=
  D.continuous_of_continuous_lift (mem_test_iff.1 hf).continuous

/-- Analytic functions are continuous. -/
theorem an_continuous {f : Config d L n → ℂ} (hf : IsAnalytic f) :
    Continuous f := continuous_of_mem_test (an_mem_test hf)

/-- Products of test functions are test functions. -/
theorem mul_mem_test' {f g : Config d L n → ℂ} (hf : f ∈ Test d L n) (hg : g ∈ Test d L n) :
    f * g ∈ Test d L n := (mem_test_iff.1 hf).mul (mem_test_iff.1 hg)

/-- Conjugates of test functions are test functions. -/
theorem conj_mem_test {f : Config d L n → ℂ} (hf : f ∈ Test d L n) :
    (fun X => conj (f X)) ∈ Test d L n :=
  Complex.conjCLE.contDiff.comp (mem_test_iff.1 hf)

/-- A function with vanishing lift vanishes. -/
theorem eq_zero_of_lift {f : Config d L n → ℂ} (h : lift f = 0) : f = 0 := by
  funext X
  obtain ⟨x, rfl⟩ := (D.isOpenQuotientMap_cover d L n).surjective X
  exact congrFun h x

/-- **Identity theorem**: an analytic function vanishing on a nonempty open set vanishes. -/
theorem an_eq_zero_of_isOpen {f : Config d L n → ℂ} (hf : IsAnalytic f)
    {O : Set (Config d L n)} (hO : IsOpen O) (hne : O.Nonempty) (h : ∀ X ∈ O, f X = 0) : f = 0 := by
  obtain ⟨X, hX⟩ := hne
  obtain ⟨x, rfl⟩ := (D.isOpenQuotientMap_cover d L n).surjective X
  refine eq_zero_of_lift (hf.eq_of_eventuallyEq analyticOnNhd_const (z₀ := x) ?_)
  filter_upwards [D.continuous_cover.continuousAt.preimage_mem_nhds (hO.mem_nhds hX)] with y hy
  exact h _ hy

/-- The ring of analytic functions on the torus has no zero divisors. -/
theorem an_eq_zero_or_of_mul {f g : Config d L n → ℂ} (hf : IsAnalytic f)
    (hg : IsAnalytic g) (h : f * g = 0) : f = 0 ∨ g = 0 := by
  by_contra! hc
  obtain ⟨X, hX⟩ := Function.ne_iff.1 hc.1
  refine hc.2 (an_eq_zero_of_isOpen hg (isOpen_ne_fun (an_continuous hf) continuous_const) ⟨X, hX⟩ ?_)
  intro Y hY
  exact (mul_eq_zero.1 (congrFun h Y)).resolve_left hY

variable [Fact (0 < L)]

/-- A continuous function vanishing almost everywhere on an open set vanishes there. -/
theorem eq_zero_on_of_ae {f : Config d L n → ℂ} (hf : Continuous f) {O : Set (Config d L n)}
    (hO : IsOpen O) (h : ∀ᵐ X, X ∈ O → f X = 0) : ∀ X ∈ O, f X = 0 := by
  have h1 : f =ᵐ[volume.restrict O] 0 := (ae_restrict_iff' hO.measurableSet).2 h
  exact Measure.eqOn_open_of_ae_eq h1 hO hf.continuousOn continuousOn_const

/-- Continuous functions on the configuration space are integrable. -/
theorem integrable_of_continuous {f : Config d L n → ℂ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Fact (0 < L)] in
/-- Plane waves are analytic. -/
theorem isAnalytic_planeWave (K : Fin n → Mode d) : IsAnalytic (planeWave L K) := by
  have h : lift (planeWave L K) = fun x : Fin n → Fin d → ℝ =>
      ((L ^ (-(n * d : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (∑ j, ∑ i, Complex.I * (momentum L (K j) i : ℂ) * (x j i : ℂ)) :=
    funext fun x => D.planeWave_cover K x
  unfold IsAnalytic
  rw [h]
  refine analyticOnNhd_const.mul (fun x _ => ((analyticAt_cexp).restrictScalars
    (𝕜 := ℝ)).comp ((?_ : AnalyticOnNhd ℝ _ Set.univ) x trivial))
  refine Finset.analyticOnNhd_fun_sum _ fun j _ => Finset.analyticOnNhd_fun_sum _ fun i _ => ?_
  exact analyticOnNhd_const.mul ((Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin d => ℝ) i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin d → ℝ) j))).analyticOnNhd _)

/-- An `L²` function orthogonal to all test functions vanishes. -/
theorem ae_eq_zero_of_integral_test {g : Config d L n → ℂ} (hg : MemLp g 2 volume)
    (h : ∀ φ ∈ Test d L n, ∫ X, g X * φ X = 0) : g =ᵐ[volume] 0 := by
  have h0 : hg.toLp g = 0 := by
    refine C.ext_coeff fun K => ?_
    rw [C.coeff_zero, coeff]
    refine Eq.trans (integral_congr_ae ?_) (h _ (conj_mem_test (an_mem_test (isAnalytic_planeWave K))))
    filter_upwards [hg.coeFn_toLp] with X hX
    rw [hX, mul_comm]
  exact hg.coeFn_toLp.symm.trans (h0 ▸ Lp.coeFn_zero _ _ _)

end NYMomentum.G

end
