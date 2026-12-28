module

public import NYMomentum.Lib.G.TwoParticle
public import NYMomentum.Lib.G.WeakEquation

/-!
# The weak equation for analytic eigenfunctions (tex 895-912)

For an eigenvector of `K_n` with an analytic representative `f`, the weak equation against
`conj φ` for a smooth `φ`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- Continuous functions define elements of `L²`. -/
theorem exists_l2_of_continuous {f : Config d L n → ℂ} (hf : Continuous f) :
    ∃ u : L2 d L n, (u : Config d L n → ℂ) =ᵐ[volume] f :=
  have h : MemLp f 2 volume :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ⟨h.toLp f, h.coeFn_toLp⟩

/-- The momentum of a smooth function is `-i∇`. -/
theorem exists_isMomentum_of_test {f : Config d L n → ℂ} (hf : f ∈ Test d L n) {u : L2 d L n}
    (hu : (u : Config d L n → ℂ) =ᵐ[volume] f) :
    ∃ Du : Fin n → Fin d → L2 d L n, IsMomentum u Du ∧
      ∀ j i, (Du j i : Config d L n → ℂ) =ᵐ[volume] fun X => -Complex.I * dT j i f X := by
  let f' : Test d L n := ⟨f, hf⟩
  have h1 : ∀ j i, ∃ v : L2 d L n, (v : Config d L n → ℂ) =ᵐ[volume]
      ((-Complex.I) • dTL j i f' : Test d L n).1 := fun j i =>
    exists_l2_of_continuous (continuous_of_mem_test ((-Complex.I) • dTL j i f' : Test d L n).2)
  choose Du hDu using h1
  refine ⟨Du, fun j i K => ?_, fun j i => hDu j i⟩
  rw [coeff_eq_cfL (hDu j i), map_smul, cfL_dTL, coeff_eq_cfL (f := f') hu, smul_eq_mul]
  linear_combination (-((momentum L (K j)).ofLp i : ℂ) * cfL K f') * Complex.I_sq

/-- The integrand of the bilinear form for real derivatives, without complex conjugation. -/
@[expose] noncomputable def biDens (W : Interaction d R) (m : Multipliers d L βs) (X : Config d L n)
    (p f : ℂ) (Dp Df : Fin n → Fin d → ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ j, ∑ i, (m.β (X j) : ℂ) * (Dp j i * Df j i)
    + (Complex.I / 2) * ∑ j, ∑ i, ((m.ξ (X j)).ofLp i : ℂ) * (p * Df j i - Dp j i * f)
    - ∑ j, (m.ζ (X j) : ℂ) * (p * f)
    + ((∑ i, ∑ j ∈ Finset.Ioi i,
        (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) : ℝ) : ℂ) * (p * f)

/-- The two integrands agree. -/
theorem formDens_eq_biDens (W : Interaction d R) (m : Multipliers d L βs)
    (X : Config d L n) (p f : ℂ) (Dp Df : Fin n → Fin d → ℂ) :
    formDens W m X (conj p) f (fun j i => -Complex.I * conj (Dp j i))
      (fun j i => -Complex.I * Df j i) = biDens W m X p f Dp Df := by
  unfold formDens biDens
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_conj, neg_neg]
  congr 1
  · congr 1
    rw [sub_eq_add_neg, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      linear_combination (-(m.β (X j) : ℂ) * (Dp j i * Df j i)) * Complex.I_sq
    · simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
  · push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm

/-- **The weak equation for an analytic eigenfunction.** -/
theorem integral_biDens (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) {lam : ℂ}
    {ψ : sector d L n} (h : (ψ, lam • ψ) ∈ (localK W m n).graph) {f : Config d L n → ℂ}
    (hf : f ∈ Test d L n) (hψ : ((ψ : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] f)
    {p : Config d L n → ℂ} (hp : p ∈ Test d L n) :
    ∫ X, biDens W m X (p X) (f X) (fun j i => dT j i p X) (fun j i => dT j i f X) =
      lam * ∫ X, p X * f X := by
  obtain ⟨Dψ, hD, hD'⟩ := exists_isMomentum_of_test hf hψ
  obtain ⟨χ, hχ⟩ := exists_l2_of_continuous (continuous_of_mem_test (conj_mem_test hp))
  obtain ⟨Dχ, hE, hE'⟩ := exists_isMomentum_of_test (conj_mem_test hp) hχ
  have h1 := weakEquation hβ W m ψ (lam • ψ) h Dψ hD χ Dχ hE
  rw [localForm_eq_integral, Submodule.coe_smul, inner_smul_right, L2.inner_def] at h1
  have h2 : ∀ᵐ X : Config d L n, ∀ j i, Dψ j i X = -Complex.I * dT j i f X :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => hD' j i
  have h3 : ∀ᵐ X : Config d L n, ∀ j i, Dχ j i X = -Complex.I * conj (dT j i p X) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => by
      have := hE' j i
      rwa [dT_conj hp] at this
  have h4 : ∫ X, formDens W m X (χ X) ((ψ : L2 d L n) X) (fun j i => Dχ j i X)
      (fun j i => Dψ j i X) =
      ∫ X, biDens W m X (p X) (f X) (fun j i => dT j i p X) (fun j i => dT j i f X) := by
    refine integral_congr_ae ?_
    filter_upwards [hψ, hχ, h2, h3] with X e1 e2 e3 e4
    simp only [e1, e2, e3, e4]
    exact formDens_eq_biDens W m X (p X) (f X) _ _
  have h5 : ∫ X, ⟪χ X, (ψ : L2 d L n) X⟫_ℂ = ∫ X, p X * f X := by
    refine integral_congr_ae ?_
    filter_upwards [hψ, hχ] with X e1 e2
    rw [e1, e2, RCLike.inner_apply, Complex.conj_conj, mul_comm]
  rw [← h4, h1, h5]

end NYMomentum.G

end
