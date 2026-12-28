module

public import NYMomentum.Defs.Coeff
public import TauCeti.Analysis.InnerProductSpace.L2.Pi

/-!
# Plane waves are a Hilbert basis

The normalized characters of `AddCircle L` form a Hilbert basis for the measure of total mass `L`.
Products over the coordinates and over the particles give the Hilbert basis `planeBasis` of
`L2 d L n`, whose vectors are the functions `planeWave L K` and whose coordinates are `coeff`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The normalized character `L^{-1/2} e^{2πikx/L}` as a vector of `L²(AddCircle L)`. -/
def char1 (L : ℝ) [Fact (0 < L)] (k : ℤ) : Lp ℂ 2 (volume : Measure (AddCircle L)) :=
  ((L ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) • ContinuousMap.toLp 2 volume ℂ (AddCircle.fourier k)

theorem coeFn_char1 (k : ℤ) : (char1 L k : AddCircle L → ℂ) =ᵐ[volume]
    fun x => ((L ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * AddCircle.fourier k x := by
  filter_upwards [Lp.coeFn_smul ((L ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
    (ContinuousMap.toLp 2 volume ℂ (AddCircle.fourier k (T := L))),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (AddCircle.fourier k (T := L))] with x h1 h2
  rw [char1, h1, Pi.smul_apply, h2, smul_eq_mul]

theorem orthonormal_char1 : Orthonormal ℂ (char1 L) := by
  have hL : (0 : ℝ) < L := Fact.out
  rw [orthonormal_iff_ite]
  intro k l
  have h := (orthonormal_iff_ite.1 (AddCircle.orthonormal_fourier (T := L))) k l
  rw [ContinuousMap.inner_toLp] at h
  rw [char1, char1, inner_smul_left, inner_smul_right, ContinuousMap.inner_toLp,
    AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure, h, ENNReal.toReal_ofReal hL.le,
    Complex.conj_ofReal]
  have : L ^ (-(1 : ℝ) / 2) * L ^ (-(1 : ℝ) / 2) * L = 1 := by
    rw [← Real.rpow_add hL, ← Real.rpow_add_one hL.ne']; norm_num
  split_ifs
  · rw [Complex.real_smul, mul_one, ← mul_assoc]; exact_mod_cast this
  · simp

theorem span_char1 : (Submodule.span ℂ (Set.range (char1 L))).topologicalClosure = ⊤ := by
  have hL : (0 : ℝ) < L := Fact.out
  have h1 : (Submodule.span ℂ (Set.range fun k : ℤ =>
      ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℂ (AddCircle.fourier k))).topologicalClosure
      = ⊤ := by
    have := (ContinuousMap.toLp_denseRange ℂ (volume : Measure (AddCircle L)) ℂ
      (p := 2) (by simp)).topologicalClosure_map_submodule AddCircle.span_fourier_closure_eq_top
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  rw [← h1]; congr 1
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rintro _ ⟨k, rfl⟩
    have hc : ((L ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos hL _).ne'
    have : ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℂ (AddCircle.fourier k) =
        ((L ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)⁻¹ • char1 L k := by
      rw [char1, inv_smul_smul₀ hc]
    change ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℂ (AddCircle.fourier k) ∈ _
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The Hilbert basis of normalized characters of `AddCircle L`. -/
def basis1 (L : ℝ) [Fact (0 < L)] : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume : Measure (AddCircle L))) :=
  HilbertBasis.mk orthonormal_char1 span_char1.ge

theorem coeFn_basis1 (k : ℤ) : (basis1 L k : AddCircle L → ℂ) =ᵐ[volume]
    fun x => ((L ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * AddCircle.fourier k x := by
  rw [basis1, HilbertBasis.coe_mk]; exact coeFn_char1 k

/-- The Hilbert basis of normalized plane waves of `L²(Λ^n)`. -/
def planeBasis (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    HilbertBasis (Fin n → Mode d) ℂ (L2 d L n) :=
  TauCeti.piHilbertBasis fun _ : Fin n => TauCeti.piHilbertBasis fun _ : Fin d => basis1 L

theorem coeFn_planeBasis (K : Fin n → Mode d) :
    (planeBasis d L n K : Config d L n → ℂ) =ᵐ[volume] planeWave L K := by
  have hL : (0 : ℝ) < L := Fact.out
  have h := TauCeti.coeFn_piHilbertBasis_of_ae_eq
    (fun _ : Fin n => TauCeti.piHilbertBasis fun _ : Fin d => basis1 L) (k := K)
    (f := fun j (x : Torus d L) => ∏ i, ((L ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * AddCircle.fourier (K j i) (x i))
    fun j => TauCeti.coeFn_piHilbertBasis_of_ae_eq (fun _ : Fin d => basis1 L)
      fun i => coeFn_basis1 (K j i)
  refine h.trans (Eventually.of_forall fun X => ?_)
  simp only [planeWave, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  rw [← pow_mul, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  congr 2; push_cast; ring

/-- The coordinates in the plane-wave basis are the Fourier coefficients. -/
theorem repr_planeBasis (ψ : L2 d L n) (K : Fin n → Mode d) :
    (planeBasis d L n).repr ψ K = coeff ψ K := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, coeff]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_planeBasis (L := L) K] with X hX
  rw [hX, RCLike.inner_apply, mul_comm]

theorem inner_planeBasis (ψ : L2 d L n) (K : Fin n → Mode d) :
    ⟪planeBasis d L n K, ψ⟫_ℂ = coeff ψ K := by
  rw [← repr_planeBasis, HilbertBasis.repr_apply_apply]

/-- Fourier coefficients determine the function. -/
theorem ext_coeff {f g : L2 d L n} (h : ∀ K, coeff f K = coeff g K) : f = g := by
  refine (planeBasis d L n).repr.injective (lp.ext (funext fun K => ?_))
  rw [repr_planeBasis, repr_planeBasis, h]

theorem coeff_add (f g : L2 d L n) (K : Fin n → Mode d) :
    coeff (f + g) K = coeff f K + coeff g K := by
  simp only [← inner_planeBasis, inner_add_right]

theorem coeff_sub (f g : L2 d L n) (K : Fin n → Mode d) :
    coeff (f - g) K = coeff f K - coeff g K := by
  simp only [← inner_planeBasis, inner_sub_right]

theorem coeff_smul (c : ℂ) (f : L2 d L n) (K : Fin n → Mode d) :
    coeff (c • f) K = c * coeff f K := by
  simp only [← inner_planeBasis, inner_smul_right]

theorem coeff_zero (K : Fin n → Mode d) : coeff (0 : L2 d L n) K = 0 := by
  simp only [← inner_planeBasis, inner_zero_right]

/-- Parseval's identity. -/
theorem hasSum_norm_coeff_sq (f : L2 d L n) : HasSum (fun K => ‖coeff f K‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by simp) ((planeBasis d L n).repr f)
  simpa [repr_planeBasis] using h

/-- The Fourier coefficient is continuous. -/
theorem continuous_coeff (K : Fin n → Mode d) : Continuous fun f : L2 d L n => coeff f K := by
  simp only [← inner_planeBasis]; fun_prop

/-- A square-summable family is the family of Fourier coefficients of a function. -/
theorem exists_coeff_eq {c : (Fin n → Mode d) → ℂ} (hc : Summable fun K => ‖c K‖ ^ 2) :
    ∃ f : L2 d L n, ∀ K, coeff f K = c K := by
  have hm : Memℓp c 2 := (memℓp_gen_iff (by simp)).2 (by simpa using hc)
  refine ⟨(planeBasis d L n).repr.symm ⟨c, hm⟩, fun K => ?_⟩
  rw [← repr_planeBasis, LinearIsometryEquiv.apply_symm_apply]; rfl

end NYMomentum.C

end
