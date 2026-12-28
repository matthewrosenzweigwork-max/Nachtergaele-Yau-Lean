module

public import NYMomentum.Lib.E.GNSLimit
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Limits of averaged states

The averages over a compact space of the values of a state at a product of fields are again values of
a state on the algebra of continuous functions. Their limits along an ultrafilter are therefore
represented on a Hilbert space.
-/

open Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate ComplexOrder

@[expose] public noncomputable section

namespace NYMomentum.E

section one

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] {𝔅 : Type*} [CStarAlgebra 𝔅] (τ : 𝔅 →L[ℂ] ℂ)

/-- Continuous functions on a compact space are integrable. -/
theorem integrable_comp (x : C(X, 𝔅)) : Integrable (fun s => τ (x s)) μ :=
  (τ.continuous.comp x.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The average of a functional over a compact space. -/
def avF : C(X, 𝔅) →ₗ[ℂ] ℂ where
  toFun x := ∫ s, τ (x s) ∂μ
  map_add' x y := by
    simp only [FunLike.coe_add, Pi.add_apply, map_add]
    exact integral_add (integrable_comp μ τ x) (integrable_comp μ τ y)
  map_smul' c x := by
    simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul _ _

variable {τ}

/-- The average of a normalized functional is normalized. -/
theorem avF_one (h1 : τ 1 = 1) : avF μ τ (1 : C(X, 𝔅)) = 1 := by
  change ∫ _, τ 1 ∂μ = 1
  simp [h1]

/-- The average of a contraction is a contraction. -/
theorem norm_avF_le (hb : ∀ x, ‖τ x‖ ≤ ‖x‖) (x : C(X, 𝔅)) : ‖avF μ τ x‖ ≤ ‖x‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun s => τ (x s)) (C := ‖x‖)
    (ae_of_all _ fun s => (hb _).trans (x.norm_coe_le_norm s))
  have h2 : ‖∫ s, τ (x s) ∂μ‖ ≤ ‖x‖ := by simpa using h
  exact h2

/-- The average of a positive functional is positive. -/
theorem avF_nonneg (hp : ∀ x, 0 ≤ τ (star x * x)) (x : C(X, 𝔅)) : 0 ≤ avF μ τ (star x * x) := by
  have h : ∀ s, τ ((star x * x) s) = (((τ (star (x s) * x s)).re : ℝ) : ℂ) := fun s =>
    Complex.ext rfl ((Complex.nonneg_iff.1 (hp (x s))).2.symm.trans (Complex.ofReal_im _).symm)
  change 0 ≤ ∫ s, τ ((star x * x) s) ∂μ
  rw [integral_congr_ae (ae_of_all _ h), integral_complex_ofReal]
  exact Complex.zero_le_real.2 (integral_nonneg fun s => (Complex.nonneg_iff.1 (hp (x s))).1)

end one

variable {X : ℕ → Type} [∀ j, TopologicalSpace (X j)] [∀ j, CompactSpace (X j)]
  [∀ j, Nonempty (X j)] [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
  (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
  {𝔅 : ℕ → Type} [∀ j, CStarAlgebra (𝔅 j)] [∀ j, Nontrivial (𝔅 j)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Limits of averaged states with approximate anticommutation relations.** -/
theorem exists_gns_average (U : Ultrafilter ℕ) (τ : ∀ j, 𝔅 j →L[ℂ] ℂ) (h1 : ∀ j, τ j 1 = 1)
    (hp : ∀ j x, 0 ≤ τ j (star x * x)) (hb : ∀ j x, ‖τ j x‖ ≤ ‖x‖)
    (F : ∀ j, X j → E → 𝔅 j) (hFc : ∀ j f, Continuous fun s => F j s f)
    (hFa : ∀ j s f g, F j s (f + g) = F j s f + F j s g)
    (hFs : ∀ j s (c : ℂ) f, F j s (c • f) = conj c • F j s f)
    (hFn : ∀ j s f, ‖F j s f‖ ≤ ‖f‖) (c : ℕ → E → E → ℂ)
    (hcar : ∀ j s f g, F j s f * star (F j s g) + star (F j s g) * F j s f = c j f g • 1)
    (hc : ∀ f g, Tendsto (fun j => c j f g) U (𝓝 ⟪f, g⟫_ℂ))
    (hcar0 : ∀ j s f g, F j s f * F j s g + F j s g * F j s f = 0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (Ω : H) (a : E →ₗ⋆[ℂ] (H →L[ℂ] H)), ‖Ω‖ = 1 ∧
      (∀ f g, a f ∘L (a g).adjoint + (a g).adjoint ∘L a f =
        ⟪f, g⟫_ℂ • ContinuousLinearMap.id ℂ H) ∧
      (∀ f g, a f ∘L a g + a g ∘L a f = 0) ∧
      ∀ w : List (Bool × E), Tendsto
        (fun j => ∫ s, τ j (w.map (lettAlg (F j s))).prod ∂μ j) U
        (𝓝 ⟪Ω, (w.map fun l => if l.1 then (a l.2).adjoint else a l.2).prod Ω⟫_ℂ) := by
  let F' : ∀ j, E → C(X j, 𝔅 j) := fun j f => ⟨fun s => F j s f, hFc j f⟩
  have hNt : ∀ j, Nontrivial C(X j, 𝔅 j) := fun j => inferInstance
  obtain ⟨H, i1, i2, i3, Ω, a, hΩ, h2, h3, h4⟩ := exists_gns_limit (𝔄 := fun j => C(X j, 𝔅 j)) U
    (fun j => avF (μ j) (τ j)) (fun j => avF_one (μ j) (h1 j))
    (fun j => avF_nonneg (μ j) (hp j)) (fun j => norm_avF_le (μ j) (hb j)) F'
    (fun j f g => ContinuousMap.ext fun s => hFa j s f g)
    (fun j c f => ContinuousMap.ext fun s => hFs j s c f)
    (fun j f => (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun s => hFn j s f) c
    (fun j f g => ContinuousMap.ext fun s => hcar j s f g) hc
    (fun j f g => ContinuousMap.ext fun s => hcar0 j s f g)
  refine ⟨H, i1, i2, i3, Ω, a, hΩ, h2, h3, fun w => ?_⟩
  refine (h4 w).congr fun j => ?_
  change ∫ s, τ j ((w.map (lettAlg (F' j))).prod s) ∂μ j = _
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  refine congrArg (τ j) ?_
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    rcases l with ⟨b, f⟩
    cases b <;> rfl

end NYMomentum.E

end
