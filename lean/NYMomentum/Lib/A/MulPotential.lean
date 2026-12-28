module

public import NYMomentum.Defs.PairPotential
public import NYMomentum.Lib.A.Periodic
public import NYMomentum.Lib.A.PlaneBasis

/-!
# Multiplication by the pair potential

`s · V_n` is a continuous, permutation-invariant real function on the compact configuration space.
Multiplication by it is a bounded self-adjoint operator `mulPot W s` on `L²(Λⁿ)`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.A

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The pair potential is continuous. -/
theorem continuous_pairPotential (W : Interaction d R) :
    Continuous (pairPotential W : Config d L n → ℝ) := by
  unfold pairPotential
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_periodic W).comp ((continuous_apply i).sub (continuous_apply j))

/-- For a symmetric kernel, twice the sum over pairs plus the diagonal is the full double sum. -/
theorem two_mul_sum_Ioi (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j + ∑ i, f i i = ∑ i, ∑ j, f i j := by
  have h1 : ∀ i, ∑ j, f i j = ∑ j ∈ Finset.Iio i, f i j + f i i + ∑ j ∈ Finset.Ioi i, f i j := by
    intro i
    have h := Finset.sum_add_sum_compl (Finset.Iio i) (f i)
    have hc : (Finset.Iio i)ᶜ = insert i (Finset.Ioi i) := by
      ext j; simp [le_iff_eq_or_lt]
    rw [hc, Finset.sum_insert (by simp)] at h
    rw [← h]; ring
  have h2 : ∑ i, ∑ j ∈ Finset.Iio i, f i j = ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.Ioi j) (by simp)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hf j i
  simp only [h1, Finset.sum_add_distrib, h2]
  ring

/-- The pair potential is invariant under permutations of the particles. -/
theorem pairPotential_comp_perm (W : Interaction d R) (σ : Equiv.Perm (Fin n))
    (X : Config d L n) : pairPotential W (X ∘ σ) = pairPotential W X := by
  have hs : ∀ (Y : Config d L n) i j, W.periodic L (Y i - Y j) = W.periodic L (Y j - Y i) :=
    fun Y i j => by rw [← periodic_neg W, neg_sub]
  have h1 := two_mul_sum_Ioi _ (hs (X ∘ σ))
  have h2 := two_mul_sum_Ioi _ (hs X)
  have h3 : ∑ i, ∑ j, W.periodic L ((X ∘ σ) i - (X ∘ σ) j) =
      ∑ i, ∑ j, W.periodic L (X i - X j) := by
    rw [← Equiv.sum_comp σ fun i => ∑ j, W.periodic L (X i - X j)]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => W.periodic L (X (σ i) - X j)
  simp only [sub_self] at h1 h2
  unfold pairPotential
  linarith

/-- `s · V_n` is essentially bounded. -/
theorem memLp_top_pot (W : Interaction d R) (s : ℝ) :
    MemLp (fun X : Config d L n => ((s * pairPotential W X : ℝ) : ℂ)) ∞ volume := by
  have hc : Continuous fun X : Config d L n => ((s * pairPotential W X : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_pairPotential W))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact memLp_top_of_bound hc.aestronglyMeasurable C
    (Eventually.of_forall fun X => hC X (Set.mem_univ X))

/-- Multiplication by `s · V_n` as a bounded operator on `L²(Λⁿ)`. -/
def mulPot (W : Interaction d R) (s : ℝ) : L2 d L n →L[ℂ] L2 d L n :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 ((memLp_top_pot W s).toLp _)

/-- `mulPot` acts as pointwise multiplication. -/
theorem coeFn_mulPot (W : Interaction d R) (s : ℝ) (ψ : L2 d L n) :
    mulPot W s ψ =ᵐ[volume] fun X => ((s * pairPotential W X : ℝ) : ℂ) * ψ X := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((memLp_top_pot (L := L) (n := n) W s).toLp _) ψ
  filter_upwards [h, (memLp_top_pot (L := L) (n := n) W s).coeFn_toLp] with X h1 h2
  rw [h2] at h1
  exact h1

/-- The potential term of `energyGraph` is a Fourier coefficient. -/
theorem integral_pot_eq_coeff (W : Interaction d R) (s : ℝ) (ψ : L2 d L n) (K : Fin n → Mode d) :
    ∫ X, conj (planeWave L K X) * ((s * pairPotential W X : ℝ) : ℂ) * ψ X =
      coeff (mulPot W s ψ) K := by
  rw [coeff]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulPot W s ψ] with X hX
  rw [hX, mul_assoc]

/-- Multiplication by a real function is self-adjoint. -/
theorem isSelfAdjoint_mulPot (W : Interaction d R) (s : ℝ) :
    IsSelfAdjoint (mulPot W s : L2 d L n →L[ℂ] L2 d L n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  change ⟪mulPot W s ψ, φ⟫_ℂ = ⟪ψ, mulPot W s φ⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulPot W s ψ, coeFn_mulPot W s φ] with X h1 h2
  rw [h1, h2, RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

/-- The defining relation of `energyGraph`, on all of `L²(Λⁿ)`. -/
def EnergyRel (W : Interaction d R) (m : (Fin n → Mode d) → ℝ) (s : ℝ) (ψ φ : L2 d L n) : Prop :=
  ∀ K, coeff φ K = (m K : ℂ) * coeff ψ K
      + ∫ X, conj (planeWave L K X) * ((s * pairPotential W X : ℝ) : ℂ) * ψ X

/-- The relation in terms of the bounded operator `mulPot`. -/
theorem energyRel_iff (W : Interaction d R) (m : (Fin n → Mode d) → ℝ) (s : ℝ) (ψ φ : L2 d L n) :
    EnergyRel W m s ψ φ ↔
      ∀ K, coeff φ K = (m K : ℂ) * coeff ψ K + coeff (mulPot W s ψ) K := by
  simp only [EnergyRel, integral_pot_eq_coeff]

/-- The energy relation is additive. -/
theorem EnergyRel.add {W : Interaction d R} {m : (Fin n → Mode d) → ℝ} {s : ℝ}
    {ψ φ ψ' φ' : L2 d L n} (h : EnergyRel W m s ψ φ) (h' : EnergyRel W m s ψ' φ') :
    EnergyRel W m s (ψ + ψ') (φ + φ') := by
  rw [energyRel_iff] at *
  intro K
  rw [map_add, coeff_add, coeff_add, coeff_add, h, h']
  ring

/-- The energy relation contains zero. -/
theorem EnergyRel.zero (W : Interaction d R) (m : (Fin n → Mode d) → ℝ) (s : ℝ) :
    EnergyRel W m s (0 : L2 d L n) 0 := by
  rw [energyRel_iff]
  intro K
  rw [map_zero, coeff_zero, mul_zero, add_zero]

/-- The energy relation is homogeneous. -/
theorem EnergyRel.smul {W : Interaction d R} {m : (Fin n → Mode d) → ℝ} {s : ℝ}
    {ψ φ : L2 d L n} (c : ℂ) (h : EnergyRel W m s ψ φ) :
    EnergyRel W m s (c • ψ) (c • φ) := by
  rw [energyRel_iff] at *
  intro K
  rw [map_smul, coeff_smul, coeff_smul, coeff_smul, h]
  ring

/-- The energy relation is single-valued. -/
theorem EnergyRel.eq_zero {W : Interaction d R} {m : (Fin n → Mode d) → ℝ} {s : ℝ}
    {φ : L2 d L n} (h : EnergyRel W m s 0 φ) : φ = 0 := by
  rw [energyRel_iff] at h
  refine ext_coeff fun K => ?_
  rw [h, map_zero, coeff_zero, mul_zero, add_zero]

end NYMomentum.A

end
