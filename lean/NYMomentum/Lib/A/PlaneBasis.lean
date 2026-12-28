module

public import NYMomentum.Defs.Coeff
public import TauCeti.Analysis.InnerProductSpace.L2.Pi

/-!
# The plane waves form a Hilbert basis

The functions `planeWave L K`, `K : Fin n → Mode d`, form a Hilbert basis of `L²(Λⁿ)`, and
`coeff ψ K` is the coordinate `⟪planeBasis K, ψ⟫`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.A

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- `L^{-1/2} exp(2π i k x / L)` as a continuous function. -/
def circleWave (L : ℝ) (k : ℤ) : C(AddCircle L, ℂ) :=
  (((√L)⁻¹ : ℝ) : ℂ) • AddCircle.fourier k

/-- The normalized exponentials are orthonormal for the volume of total mass `L`. -/
theorem orthonormal_circleWave :
    Orthonormal ℂ fun k => ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (AddCircle L)) ℂ
      (circleWave L k) := by
  have hL : 0 < L := Fact.out
  rw [orthonormal_iff_ite]
  intro i j
  have h := orthonormal_iff_ite.1 (AddCircle.orthonormal_fourier (T := L)) i j
  rw [ContinuousMap.inner_toLp, AddCircle.integral_haarAddCircle] at h
  rw [ContinuousMap.inner_toLp, ← h, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hs : (((√L)⁻¹ : ℝ) : ℂ) * (((√L)⁻¹ : ℝ) : ℂ) = ((L⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hL.le]
  simp only [circleWave, smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
    Complex.real_smul]
  rw [← hs]
  ring

/-- The normalized exponentials are complete. -/
theorem orthogonal_span_circleWave :
    (Submodule.span ℂ (Set.range fun k => ContinuousMap.toLp (E := ℂ) 2
      (volume : Measure (AddCircle L)) ℂ (circleWave L k)))ᗮ = ⊥ := by
  have hL : 0 < L := Fact.out
  refine (Submodule.eq_bot_iff _).2 fun h hh => ?_
  rw [Submodule.mem_orthogonal] at hh
  have hm : MemLp h 2 (AddCircle.haarAddCircle (T := L)) := (Lp.memLp h).haarAddCircle
  have h0 : hm.toLp h = 0 := by
    apply (AddCircle.fourierBasis (T := L)).repr.injective
    rw [map_zero]
    ext k
    rw [AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_congr_ae hm.coeFn_toLp,
      AddCircle.fourierCoeff, AddCircle.integral_haarAddCircle]
    have hk := hh _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [L2.inner_def] at hk
    have hs : (((√L)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      simpa using (Real.sqrt_pos.2 hL).ne'
    have : (((√L)⁻¹ : ℝ) : ℂ) * ∫ x, AddCircle.fourier (-k) x • h x = 0 := by
      rw [← hk, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        (volume : Measure (AddCircle L)) (circleWave L k)] with x hx
      rw [hx, RCLike.inner_apply', circleWave, smul_apply, smul_eq_mul, smul_eq_mul,
        map_mul, Complex.conj_ofReal, AddCircle.fourier_neg, mul_assoc]
    rw [(mul_eq_zero.1 this).resolve_left hs, smul_zero]
    rfl
  have h1 : h =ᵐ[AddCircle.haarAddCircle (T := L)] 0 := by
    refine hm.coeFn_toLp.symm.trans ?_
    rw [h0]
    exact Lp.coeFn_zero _ _ _
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact Measure.ae_smul_measure h1 (ENNReal.ofReal L)

/-- The Hilbert basis `L^{-1/2} exp(2π i k x / L)` of `L²(ℝ / Lℤ)`. -/
def circleBasis (L : ℝ) [Fact (0 < L)] :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (volume : Measure (AddCircle L))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_circleWave orthogonal_span_circleWave

/-- The basis functions of `circleBasis`. -/
theorem coeFn_circleBasis (k : ℤ) : circleBasis L k =ᵐ[volume] circleWave L k := by
  rw [circleBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact ContinuousMap.coeFn_toLp _ _

/-- The product basis of `L²(Λ)`. -/
def torusBasis (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    HilbertBasis (Mode d) ℂ (Lp ℂ 2 (volume : Measure (Torus d L))) :=
  TauCeti.piHilbertBasis fun _ : Fin d => circleBasis L

/-- The basis functions of `torusBasis`. -/
theorem coeFn_torusBasis (k : Mode d) :
    torusBasis d L k =ᵐ[volume] fun x => ∏ i, circleWave L (k i) (x i) :=
  TauCeti.coeFn_piHilbertBasis_of_ae_eq (fun _ : Fin d => circleBasis L)
    fun i => coeFn_circleBasis (k i)

/-- The plane-wave basis of `L²(Λⁿ)`. -/
def planeBasis (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    HilbertBasis (Fin n → Mode d) ℂ (L2 d L n) :=
  TauCeti.piHilbertBasis fun _ : Fin n => torusBasis d L

/-- The plane wave is the product of its one-dimensional factors. -/
theorem planeWave_eq_prod (K : Fin n → Mode d) (X : Config d L n) :
    planeWave L K X = ∏ j, ∏ i, circleWave L (K j i) (X j i) := by
  have hL : 0 < L := Fact.out
  have hs : (L ^ (-(n * d : ℝ) / 2) : ℝ) = ∏ _j : Fin n, ∏ _i : Fin d, (√L)⁻¹ := by
    rw [Finset.prod_const, Finset.prod_const, ← pow_mul, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_neg hL.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  rw [planeWave, hs]
  simp only [circleWave, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Complex.ofReal_prod]

/-- The basis vectors of `planeBasis` are the plane waves. -/
theorem coeFn_planeBasis (K : Fin n → Mode d) :
    planeBasis d L n K =ᵐ[volume] planeWave L K := by
  have h := TauCeti.coeFn_piHilbertBasis_of_ae_eq (fun _ : Fin n => torusBasis d L)
    fun j => coeFn_torusBasis (K j)
  refine h.trans (Eventually.of_forall fun X => ?_)
  exact (planeWave_eq_prod K X).symm

/-- The Fourier coefficient is the coordinate in the plane-wave basis. -/
theorem coeff_eq_inner (ψ : L2 d L n) (K : Fin n → Mode d) :
    coeff ψ K = ⟪planeBasis d L n K, ψ⟫_ℂ := by
  rw [coeff, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_planeBasis (L := L) K] with X hX
  rw [hX, RCLike.inner_apply']

/-- An `L²` function is determined by its Fourier coefficients. -/
theorem ext_coeff {ψ φ : L2 d L n} (h : ∀ K, coeff ψ K = coeff φ K) : ψ = φ := by
  apply (planeBasis d L n).repr.injective
  ext K
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, ← coeff_eq_inner,
    ← coeff_eq_inner, h]

/-- The Fourier coefficient is additive. -/
theorem coeff_add (ψ φ : L2 d L n) (K : Fin n → Mode d) :
    coeff (ψ + φ) K = coeff ψ K + coeff φ K := by
  simp only [coeff_eq_inner, inner_add_right]

/-- The Fourier coefficient is homogeneous. -/
theorem coeff_smul (c : ℂ) (ψ : L2 d L n) (K : Fin n → Mode d) :
    coeff (c • ψ) K = c * coeff ψ K := by
  simp only [coeff_eq_inner, inner_smul_right]

/-- The Fourier coefficients of zero vanish. -/
theorem coeff_zero (K : Fin n → Mode d) : coeff (0 : L2 d L n) K = 0 := by
  simp only [coeff_eq_inner, inner_zero_right]

end NYMomentum.A

end
