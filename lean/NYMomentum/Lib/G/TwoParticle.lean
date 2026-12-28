module

public import NYMomentum.Defs.ExpNormSq
public import NYMomentum.Defs.HamiltonianN
public import NYMomentum.Lib.A.EnergyOperator
public import NYMomentum.Lib.G.Calculus
public import NYMomentum.Lib.G.LPairMain

/-!
# Analytic solutions of the Schrödinger equation vanish (tex 772-800, 1244-1262)

If `H_n u = v` for `n ≥ 2` and both `u` and `v` have real analytic representatives, then the
potential term is real analytic, and `l:pair` shows that `u = 0`. The same holds for symbols of
second order with constant coefficients in place of the kinetic energy.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- `dT` as a linear map on test functions. -/
@[expose] noncomputable def dTL (j : Fin n) (i : Fin d) : Test d L n →ₗ[ℂ] Test d L n where
  toFun f := ⟨dT j i f.1, dT_mem_test f.2 j i⟩
  map_add' f g := Subtype.ext (dT_add f.2 g.2 j i)
  map_smul' c f := Subtype.ext (dT_smul c f.2 j i)

/-- Fourier coefficients as linear functionals on test functions. -/
@[expose] noncomputable def cfL (K : Fin n → Mode d) : Test d L n →ₗ[ℂ] ℂ where
  toFun f := ∫ X, conj (planeWave L K X) * f.1 X
  map_add' f g := by
    have hc := continuous_of_mem_test (conj_mem_test (an_mem_test (isAnalytic_planeWave (L := L) K)))
    have h := integral_add (integrable_of_continuous (hc.mul (continuous_of_mem_test f.2)))
      (integrable_of_continuous (hc.mul (continuous_of_mem_test g.2)))
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun X => ?_)) h
    exact mul_add _ _ _
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    change conj (planeWave L K X) * (c * f.1 X) = _
    ring

/-- The Fourier coefficients of a derivative. -/
theorem cfL_dTL (K : Fin n → Mode d) (j : Fin n) (i : Fin d) (f : Test d L n) :
    cfL K (dTL j i f) = Complex.I * ((momentum L (K j)).ofLp i : ℂ) * cfL K f := by
  have hp := an_mem_test (isAnalytic_planeWave (L := L) K)
  change ∫ X, conj (planeWave L K X) * dT j i f.1 X = _ * ∫ X, conj (planeWave L K X) * f.1 X
  rw [integral_mul_dT (conj_mem_test hp) f.2, dT_conj hp, dT_planeWave, ← integral_const_mul,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- The Fourier coefficients of an `L²` function with a smooth representative. -/
theorem coeff_eq_cfL {u : L2 d L n} {f : Test d L n} (h : (u : Config d L n → ℂ) =ᵐ[volume] f.1)
    (K : Fin n → Mode d) : coeff u K = cfL K f := by
  refine integral_congr_ae ?_
  filter_upwards [h] with X hX
  rw [hX]

/-- The differential operator `b |P|² + α · P + c`, with `P = -i∇`, on test functions. -/
@[expose] noncomputable def symbolOp (b c : ℝ) (α : Space d) (f : Test d L n) : Test d L n :=
  (b : ℂ) • (∑ j, ∑ i, -dTL j i (dTL j i f)) +
    (∑ j, ∑ i, (-(Complex.I * (α.ofLp i : ℂ))) • dTL j i f) + (c : ℂ) • f

omit [Fact (0 < L)] in
/-- The operator `symbolOp` preserves analyticity. -/
theorem isAnalytic_symbolOp (b c : ℝ) (α : Space d) {f : Test d L n} (hf : IsAnalytic f.1) :
    IsAnalytic (symbolOp b c α f).1 := by
  have h : (symbolOp b c α f).1 = (b : ℂ) • (∑ j, ∑ i, (-1 : ℂ) • dT j i (dT j i f.1)) +
      (∑ j, ∑ i, (-(Complex.I * (α.ofLp i : ℂ))) • dT j i f.1) + (c : ℂ) • f.1 := by
    simp only [symbolOp, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, dTL,
      LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_neg, neg_one_smul]
  rw [h]
  refine an_add (an_add (an_const_smul ?_ _) ?_) (an_const_smul hf _)
  · exact isAnalytic_sum _ fun j _ => isAnalytic_sum _ fun i _ =>
      an_const_smul (isAnalytic_dT (isAnalytic_dT hf j i) j i) _
  · exact isAnalytic_sum _ fun j _ => isAnalytic_sum _ fun i _ =>
      an_const_smul (isAnalytic_dT hf j i) _

/-- `symbolOp` acts in Fourier space as multiplication by its symbol. -/
theorem cfL_symbolOp (b c : ℝ) (α : Space d) (f : Test d L n) (K : Fin n → Mode d) :
    cfL K (symbolOp b c α f) = ((b * (∑ j, ‖momentum L (K j)‖ ^ 2) +
      (∑ j, ⟪α, momentum L (K j)⟫_ℝ) + c : ℝ) : ℂ) * cfL K f := by
  have h1 : ∀ j, ((‖momentum L (K j)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ((momentum L (K j)).ofLp i : ℂ) * ((momentum L (K j)).ofLp i : ℂ) := fun j => by
    rw [EuclideanSpace.real_norm_sq_eq]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∀ j, ((⟪α, momentum L (K j)⟫_ℝ : ℝ) : ℂ) =
      ∑ i, (α.ofLp i : ℂ) * ((momentum L (K j)).ofLp i : ℂ) := fun j => by
    rw [PiLp.inner_apply]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  simp only [symbolOp, map_add, map_smul, map_sum, map_neg, cfL_dTL, smul_eq_mul]
  rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_sum]
  simp only [h1, h2, add_mul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-(b : ℂ) * ((momentum L (K j)).ofLp i : ℂ) ^ 2 * cfL K f) * Complex.I_sq
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-(α.ofLp i : ℂ) * ((momentum L (K j)).ofLp i : ℂ) * cfL K f) * Complex.I_sq

/-- The multipliers of the homogeneous case: `β = 1`, `ζ = 0`, `ξ = 0`. -/
@[expose] noncomputable def unitMultipliers (d : ℕ) (L : ℝ) [Fact (0 < L)] : Multipliers d L 1 where
  ζ := fun _ => 0
  ξ := fun _ => 0
  β := fun _ => 1
  meas := ⟨measurable_const, measurable_const, measurable_const⟩
  bdd := ⟨1, Eventually.of_forall fun _ => by simp⟩
  lower := Eventually.of_forall fun _ => le_rfl

/-- The zero distribution. -/
@[expose] noncomputable def zeroDist (d : ℕ) (L : ℝ) (n : ℕ) : Dist d L n where
  toFun := 0
  bound := ⟨0, 0, fun φ S _ => by simp⟩

/-- **Analytic solutions vanish**, for a second-order symbol with constant coefficients. -/
theorem eq_zero_of_energyRel (W : Interaction d R) (hW : Standing W L) (hn : 2 ≤ n) (b c : ℝ)
    (α : Space d) {s : ℝ} (hs : s ≠ 0) {mK : (Fin n → Mode d) → ℝ}
    (hm : ∀ K, mK K = b * (∑ j, ‖momentum L (K j)‖ ^ 2) + (∑ j, ⟪α, momentum L (K j)⟫_ℝ) + c)
    {u v : L2 d L n} (h : A.EnergyRel W mK s u v) {f g : Config d L n → ℂ} (hf : IsAnalytic f)
    (hg : IsAnalytic g) (huf : (u : Config d L n → ℂ) =ᵐ[volume] f)
    (hvg : (v : Config d L n → ℂ) =ᵐ[volume] g) : u = 0 := by
  let f' : Test d L n := ⟨f, an_mem_test hf⟩
  let g' : Test d L n := ⟨g, an_mem_test hg⟩
  let F : Test d L n := g' - symbolOp b c α f'
  have hF : IsAnalytic F.1 := an_sub hg (isAnalytic_symbolOp b c α (f := f') hf)
  have hFc := continuous_of_mem_test F.2
  have hFm : MemLp F.1 2 volume :=
    hFc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : A.mulPot W s u = hFm.toLp F.1 := by
    refine A.ext_coeff fun K => ?_
    have h2 := (A.energyRel_iff W mK s u v).1 h K
    rw [coeff_eq_cfL (f := F) hFm.coeFn_toLp K, map_sub, cfL_symbolOp, ← hm,
      ← coeff_eq_cfL (f := g') hvg, ← coeff_eq_cfL (f := f') huf, h2]
    ring
  have h3 : ∀ᵐ X : Config d L n, ((s * pairPotential W X : ℝ) : ℂ) * f X = F.1 X := by
    have h4 := A.coeFn_mulPot W s u
    rw [h1] at h4
    filter_upwards [h4, hFm.coeFn_toLp, huf] with X e1 e2 e3
    rw [← e2, e1, e3]
  have h5 : (s : ℂ) • f = 0 := by
    refine lPair one_pos W hW hn (unitMultipliers d L) (zeroDist d L 1) _ F.1
      (an_const_smul hf _) hF fun φ hφ => ?_
    simp only [zeroDist, LinearMap.zero_apply, Finset.sum_const_zero, zero_add]
    refine integral_congr_ae ?_
    filter_upwards [h3] with X hX
    have h6 : (∑ i, ∑ j ∈ Finset.Ioi i, ((unitMultipliers d L).β (X i) +
        (unitMultipliers d L).β (X j)) / 2 * W.periodic L (X i - X j)) = pairPotential W X := by
      simp only [unitMultipliers, pairPotential]
      norm_num
    rw [h6, ← hX, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have h7 : f = 0 := (smul_eq_zero.1 h5).resolve_left (by exact_mod_cast hs)
  refine Lp.ext (huf.trans ?_)
  rw [h7]
  exact (Lp.coeFn_zero _ _ _).symm

/-- **The lemma used in `lem:two`** (tex 1244-1262): if `H_n u = v` with `n ≥ 2`, and both `u` and `v`
have real analytic representatives, then `u = 0`. -/
theorem eq_zero_of_hamiltonianN (W : Interaction d R) (hW : Standing W L) (hn : 2 ≤ n)
    {u v : sector d L n} (h : (u, v) ∈ (hamiltonianN W L n).graph) {f g : Config d L n → ℂ}
    (hf : IsAnalytic f) (hg : IsAnalytic g)
    (huf : ((u : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] f)
    (hvg : ((v : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] g) : u = 0 := by
  unfold hamiltonianN at h
  rw [A.graph_energyGraph] at h
  refine Subtype.ext (eq_zero_of_energyRel W hW hn (1 / 2) 0 0 one_ne_zero (fun K => ?_) h hf hg
    huf hvg)
  simp only [inner_zero_left, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `l:analytic` for a finite norm `‖ψ‖_{a,n}`. -/
theorem exists_isAnalytic_of_expNormSq (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) {ψ : L2 d L n}
    (h : expNormSq a ψ ≠ ∞) :
    ∃ f : Config d L n → ℂ, IsAnalytic f ∧ (ψ : Config d L n → ℂ) =ᵐ[volume] f := by
  refine D.exists_isAnalytic_of_weighted hn ha ψ ((ENNReal.summable_toReal h).congr fun K =>
    ENNReal.toReal_ofReal ?_)
  exact mul_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (sq_nonneg _)

/-- An eigenfunction of `H_n`, `n ≥ 2`, has no finite exponential moment. -/
theorem expNormSq_eigenfunction (W : Interaction d R) (hW : Standing W L) (hn : 2 ≤ n) {a : ℝ}
    (ha : 0 < a) (E : ℝ) (ψ : sector d L n) (h0 : ψ ≠ 0)
    (h : (ψ, (E : ℂ) • ψ) ∈ (hamiltonianN W L n).graph) : expNormSq a (ψ : L2 d L n) = ∞ := by
  by_contra hfin
  obtain ⟨f, hf, hψ⟩ := exists_isAnalytic_of_expNormSq (by omega) ha hfin
  refine h0 (eq_zero_of_hamiltonianN W hW hn h hf (an_const_smul hf (E : ℂ)) hψ ?_)
  filter_upwards [Lp.coeFn_smul (E : ℂ) (ψ : L2 d L n), hψ] with X h1 h2
  rw [Submodule.coe_smul, h1, Pi.smul_apply, Pi.smul_apply, h2]

end NYMomentum.G

end
