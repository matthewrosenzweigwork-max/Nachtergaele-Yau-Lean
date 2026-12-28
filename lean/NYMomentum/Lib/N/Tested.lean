module

public import NYMomentum.Lib.N.Current

/-!
# The current tested against a smooth function of position (tex 2805-2811)
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.N

open B I

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- `A ↦ Tr(Γ A)` as a linear map. -/
noncomputable def evₗ (Γ : DensityMatrix d L) : (Fock d L →L[ℂ] Fock d L) →ₗ[ℂ] ℂ where
  toFun := ev Γ
  map_add' := ev_add Γ
  map_smul' c A := ev_smul Γ c A

theorem evₗ_apply (Γ : DensityMatrix d L) (A : Fock d L →L[ℂ] Fock d L) :
    evₗ Γ A = ContinuousLinearMap.trace (Γ.op ∘L A) := by rw [evₗ]; rfl

/-- `conj e_k · e_l = L^{-d} e^{i(q_l - q_k)x}`. -/
theorem conj_planeWave1_mul (k l : Mode d) (x : Torus d L) :
    conj (planeWave1 L k x) * planeWave1 L l x =
      (((L : ℂ) ^ d)⁻¹) * ∏ i, AddCircle.fourier (l i - k i) (x i) := by
  have h1 : (((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) * ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) = ((L : ℂ) ^ d)⁻¹ := by
    rw [← Complex.ofReal_mul, E.sq_normalization]; push_cast; rfl
  have h2 : (∏ i, conj (AddCircle.fourier (k i) (x i))) * ∏ i, AddCircle.fourier (l i) (x i) =
      ∏ i, AddCircle.fourier (l i - k i) (x i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← AddCircle.fourier_neg, ← AddCircle.fourier_add, neg_add_eq_sub]
  unfold planeWave1
  rw [map_mul, Complex.conj_ofReal, map_prod, ← h1, ← h2]
  ring

/-- `Tr(Γ ∇a^*Δa(x))` in terms of the two-point function of the modes. -/
theorem ev_adjoint_field_comp (Γ : DensityMatrix d L) (S : Finset (Mode d)) (u v : Mode d → ℂ)
    (x : Torus d L) :
    ContinuousLinearMap.trace (Γ.op ∘L (field S u x).adjoint ∘L field S v x) =
      ∑ k ∈ S, ∑ l ∈ S, (conj (u k) * v l * (conj (planeWave1 L k x) * planeWave1 L l x)) *
        ContinuousLinearMap.trace (Γ.op ∘L (annihilation (pw L k)).adjoint ∘L annihilation (pw L l)) := by
  rw [← evₗ_apply, adjoint_field_comp, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, evₗ_apply, smul_eq_mul]

omit [Fact (0 < L)] in
/-- A function on the torus with smooth periodic lift is continuous. -/
theorem continuous_of_contDiff_lift {g : Torus d L → ℂ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin d → ℝ => g fun i => (x i : AddCircle L)) :
    Continuous g := by
  have h : IsOpenQuotientMap (Pi.map fun (_ : Fin d) (y : ℝ) => (y : AddCircle L)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact h.continuous_comp_iff.1 hg.continuous

theorem tested (Γ : DensityMatrix d L) (S : Finset (Mode d)) (i : Fin d) (g : Torus d L → ℂ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin d → ℝ => g fun i => (x i : AddCircle L)) :
    ∫ x : Torus d L, g x * ContinuousLinearMap.trace
        (Γ.op ∘L (gradField L S 1 i x).adjoint ∘L lapField L S 1 x) =
      Complex.I * ∑ p ∈ S, ∑ q ∈ S, (((momentum L p).ofLp i * ‖momentum L q‖ ^ 2 : ℝ) : ℂ) *
        (((L ^ d)⁻¹ : ℂ) * ∫ x : Torus d L, g x * ∏ i, AddCircle.fourier (q i - p i) (x i)) *
        ContinuousLinearMap.trace (Γ.op ∘L (annihilation (pw L p)).adjoint ∘L annihilation (pw L q)) := by
  have hgc := continuous_of_contDiff_lift hg
  set T : Mode d → Mode d → ℂ := fun p q =>
    ContinuousLinearMap.trace (Γ.op ∘L (annihilation (pw L p)).adjoint ∘L annihilation (pw L q)) with hT
  set u : Mode d → ℂ := fun k => (1 : Mode d → ℂ) k * (Complex.I * (momentum L k).ofLp i)
  set v : Mode d → ℂ := fun k => (1 : Mode d → ℂ) k * (-(‖momentum L k‖ ^ 2 : ℝ) : ℂ)
  have h1 : ∀ x, g x * ContinuousLinearMap.trace
        (Γ.op ∘L (gradField L S 1 i x).adjoint ∘L lapField L S 1 x) =
      ∑ p ∈ S, ∑ q ∈ S, (conj (u p) * v q * (conj (planeWave1 L p x) * planeWave1 L q x)) * g x * T p q := by
    intro x
    rw [gradField_eq, lapField_eq, ev_adjoint_field_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_assoc, mul_comm (g x)]
  have hi : ∀ p q, Integrable fun x : Torus d L =>
      (conj (u p) * v q * (conj (planeWave1 L p x) * planeWave1 L q x)) * g x * T p q := fun p q =>
    (((continuous_coef u v p q).mul hgc).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_congr_ae (.of_forall h1),
    integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi p q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => hi p q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h2 : ∫ x : Torus d L, (conj (u p) * v q * (conj (planeWave1 L p x) * planeWave1 L q x)) * g x =
      conj (u p) * v q * ((((L : ℂ) ^ d)⁻¹) *
        ∫ x : Torus d L, g x * ∏ i, AddCircle.fourier (q i - p i) (x i)) := by
    rw [← integral_const_mul (((L : ℂ) ^ d)⁻¹), ← integral_const_mul (conj (u p) * v q)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [conj_planeWave1_mul]
    ring
  rw [integral_mul_const, h2]
  have h3 : conj (u p) * v q =
      Complex.I * (((momentum L p).ofLp i * ‖momentum L q‖ ^ 2 : ℝ) : ℂ) := by
    simp only [u, v, Pi.one_apply, one_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_mul]
    ring
  rw [h3]
  change _ = Complex.I * ((((momentum L p).ofLp i * ‖momentum L q‖ ^ 2 : ℝ) : ℂ) * _ * T p q)
  ring

end NYMomentum.N

end
