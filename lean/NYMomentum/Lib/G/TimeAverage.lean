module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral

/-!
# Averages in time of a unitary evolution (tex 778-795)

For a self-adjoint operator `A` and `η ∈ C_c^1(ℝ)`, the average `u_η = ∫ η(t) e^{-itA} ψ dt` belongs to
the domain of `A`, and `A u_η = -i u_{η'}`, for every vector `ψ`.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.G

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- `e^{-itA}`. -/
@[expose] noncomputable def flow (hA : IsSelfAdjoint A) (t : ℝ) : H →L[ℂ] H :=
  (A.spectralPVM hA).integral (TauCeti.BoundedBorelFunction.expSymbol (-t))

/-- The evolution is strongly continuous. -/
theorem continuous_flow (hA : IsSelfAdjoint A) (x : H) : Continuous fun t => flow hA t x :=
  ((A.spectralPVM hA).continuous_integral_expSymbol_apply x).comp continuous_neg

theorem flow_comp (hA : IsSelfAdjoint A) (s t : ℝ) (x : H) :
    flow hA s (flow hA t x) = flow hA (s + t) x := by
  unfold flow
  rw [neg_add, TauCeti.BoundedBorelFunction.expSymbol_add, map_mul]
  rfl

theorem flow_zero (hA : IsSelfAdjoint A) (x : H) : flow hA 0 x = x := by
  unfold flow
  rw [neg_zero, TauCeti.BoundedBorelFunction.expSymbol_zero, map_one]
  rfl

/-- The adjoint of the evolution is the backward evolution. -/
theorem inner_flow (hA : IsSelfAdjoint A) (t : ℝ) (x y : H) :
    ⟪flow hA t x, y⟫_ℂ = ⟪x, flow hA (-t) y⟫_ℂ := by
  have h : (flow hA t).adjoint = flow hA (-t) := by
    unfold flow
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      TauCeti.BoundedBorelFunction.star_expSymbol]
  rw [← h, ContinuousLinearMap.adjoint_inner_right]

/-- The evolution is isometric. -/
theorem norm_flow (hA : IsSelfAdjoint A) (t : ℝ) (x : H) : ‖flow hA t x‖ = ‖x‖ := by
  have h : ⟪flow hA t x, flow hA t x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [inner_flow, flow_comp, neg_add_cancel, flow_zero]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

/-- The derivative of `e^{itA} z` for `z` in the domain. -/
theorem hasDerivAt_flow_neg (hA : IsSelfAdjoint A) (z : A.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => flow hA (-s) (z : H)) (flow hA (-t) (Complex.I • A z)) t := by
  have hz : (z : H) ∈ ((A.spectralPVM hA).spectralIntegral (fun s : ℝ => (s : ℂ))
      Complex.continuous_ofReal.measurable).domain := by
    rw [hA.spectralIntegral_ofReal_spectralPVM]; exact z.2
  have h0 := (A.spectralPVM hA).hasDerivAt_expGroup_apply_zero hz
  have h1 : (A.spectralPVM hA).spectralIntegral (fun s : ℝ => (s : ℂ))
      Complex.continuous_ofReal.measurable ⟨z, hz⟩ = A z :=
    (hA.spectralIntegral_ofReal_spectralPVM.le).2 rfl
  rw [h1] at h0
  have h2 : HasDerivAt (fun s : ℝ => flow hA (-s) (z : H)) (Complex.I • A z) 0 := by
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [flow, neg_neg, TauCeti.ProjValMeasure.expGroup_apply]
  have h3 : HasDerivAt (fun s : ℝ => flow hA (-(s - t)) (z : H)) (Complex.I • A z) t := by
    have h4 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h5 := HasDerivAt.scomp_of_eq t h2 h4 (sub_self t).symm
    rw [one_smul] at h5
    exact h5
  have h6 := (((flow hA (-t)).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t h3
  refine h6.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change _ = flow hA (-t) (flow hA (-(s - t)) (z : H))
  rw [flow_comp]
  exact congrArg (fun r : ℝ => flow hA r (z : H)) (by ring)

/-- **The average in time belongs to the domain** (tex 789-794). -/
theorem average_mem_graph (hA : IsSelfAdjoint A) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (ψ : H) :
    (∫ t, η t • flow hA t ψ, (-Complex.I) • ∫ t, deriv η t • flow hA t ψ) ∈ A.graph := by
  rw [hA.mem_graph_iff_forall_inner_eq]
  intro z
  have hη' : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hc' : HasCompactSupport (deriv η) := hc.deriv
  have hf := continuous_flow hA ψ
  have h1 : ∀ (θ : ℝ → ℝ), Continuous θ → HasCompactSupport θ → ∀ y : H,
      ⟪∫ t, θ t • flow hA t ψ, y⟫_ℂ = ∫ t, (θ t : ℂ) * ⟪ψ, flow hA (-t) y⟫_ℂ := by
    intro θ hθ hθc y
    have hi : Integrable fun t => θ t • flow hA t ψ :=
      (hθ.smul hf).integrable_of_hasCompactSupport hθc.smul_right
    rw [← inner_conj_symm, ← integral_inner hi, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [inner_conj_symm, ← inner_flow, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
  have hG : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪ψ, flow hA (-s) (z : H)⟫_ℂ)
      (Complex.I * ⟪ψ, flow hA (-t) (A z)⟫_ℂ) t := by
    intro t
    have h := (((innerSL ℂ ψ).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_flow_neg hA z t)
    refine h.congr_deriv ?_
    change ⟪ψ, flow hA (-t) (Complex.I • A z)⟫_ℂ = _
    rw [map_smul, inner_smul_right]
  have hη2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (η s : ℂ)) ((deriv η t : ℝ) : ℂ) t := fun t =>
    ((hη.differentiable one_ne_zero t).hasDerivAt).ofReal_comp
  have hcont : ∀ y : H, Continuous fun t : ℝ => ⟪ψ, flow hA (-t) y⟫_ℂ := fun y =>
    continuous_const.inner ((continuous_flow hA y).comp continuous_neg)
  have hint : ∀ (θ : ℝ → ℝ), Continuous θ → HasCompactSupport θ → ∀ g : ℝ → ℂ, Continuous g →
      Integrable ((fun t => (θ t : ℂ)) * g) := by
    intro θ hθ hθc g hg
    refine ((Complex.continuous_ofReal.comp hθ).mul hg).integrable_of_hasCompactSupport ?_
    exact (hθc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).mul_right
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t : ℝ => (η t : ℂ)) (u' := fun t => ((deriv η t : ℝ) : ℂ))
    (v := fun t : ℝ => ⟪ψ, flow hA (-t) (z : H)⟫_ℂ)
    (v' := fun t => Complex.I * ⟪ψ, flow hA (-t) (A z)⟫_ℂ) (fun t _ => hη2 t) (fun t _ => hG t)
    (hint η hη.continuous hc _ (continuous_const.mul (hcont _))) (hint _ hη' hc' _ (hcont _))
    (hint η hη.continuous hc _ (hcont _))
  rw [inner_smul_left, h1 _ hη' hc', h1 _ hη.continuous hc]
  have h2 : ∫ t, (η t : ℂ) * (Complex.I * ⟪ψ, flow hA (-t) (A z)⟫_ℂ) =
      Complex.I * ∫ t, (η t : ℂ) * ⟪ψ, flow hA (-t) (A z)⟫_ℂ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t => by ring)
  rw [h2] at hparts
  rw [map_neg, Complex.conj_I, neg_neg]
  linear_combination Complex.I * hparts -
    (∫ t, (η t : ℂ) * ⟪ψ, flow hA (-t) (A z)⟫_ℂ) * Complex.I_sq

/-- A vector whose averages in time over an interval vanish is zero (tex 796-799). -/
theorem eq_zero_of_averages (hA : IsSelfAdjoint A) (ψ : H) {s t : ℝ} (hst : s < t)
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo s t → ∫ τ, η τ • flow hA τ ψ = 0) : ψ = 0 := by
  have h1 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure ℝ))
    (f := fun τ => flow hA τ ψ) (U := Set.Ioo s t)
    ((continuous_flow hA ψ).locallyIntegrable.locallyIntegrableOn _) h
  have h2 : (volume.restrict (Set.Ioo s t)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simpa using hst
  have := ae_neBot.2 h2
  obtain ⟨τ, hτ⟩ := ((ae_restrict_iff' measurableSet_Ioo).2 h1).exists
  rw [← norm_eq_zero, ← norm_flow hA τ, hτ, norm_zero]

end NYMomentum.G

end
