module

public import NYMomentum.Lib.A.PlaneBasis
public import NYMomentum.Lib.B.OccupationFourier
public import NYMomentum.Lib.E.Fields
public import NYMomentum.Lib.E.PairComm
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Point evaluations with a finite momentum cutoff

`dl S z` is the point mass at `z` projected to the finitely many modes in `S`. The integral
`∫ dz a(δ_z)* a(W_z f) a(δ_z)` with cut-off point masses converges to the commutator of `a(f)` with
the pair potential.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The point mass at `z`, projected to the modes in `S`. -/
def dl (S : Finset (Mode d)) (z : Torus d L) : H1 d L :=
  ∑ k ∈ S, conj (planeWave1 L k z) • pw L k

/-- One-particle plane waves are continuous. -/
theorem continuous_planeWave1 (k : Mode d) : Continuous (planeWave1 L k) := by
  unfold planeWave1; fun_prop

/-- `dl` depends continuously on the point. -/
theorem continuous_dl (S : Finset (Mode d)) : Continuous (dl S : Torus d L → H1 d L) :=
  continuous_finsetSum _ fun k _ =>
    (Complex.continuous_conj.comp (continuous_planeWave1 k)).smul continuous_const

/-- The contraction with `dl`. -/
theorem contr_dl (S : Finset (Mode d)) (z : Torus d L) (Ψ : L2 d L (n + 1)) :
    contr (dl S z) Ψ = ∑ k ∈ S, planeWave1 L k z • contr (pw L k) Ψ := by
  simp only [contr, dl, ins, map_sum, map_smul, map_smulₛₗ, Complex.conj_conj,
    ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_smul, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]

/-- The projection to the functions whose first momentum lies in `S`. -/
def cutP (S : Finset (Mode d)) : L2 d L (n + 1) →L[ℂ] L2 d L (n + 1) :=
  ∑ k ∈ S, ins 0 (pw L k) ∘L contr (pw L k)

/-- `cutP` applied. -/
theorem cutP_apply (S : Finset (Mode d)) (Ψ : L2 d L (n + 1)) :
    cutP S Ψ = ∑ k ∈ S, ins 0 (pw L k) (contr (pw L k) Ψ) := by
  simp only [cutP, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]

/-- `cutP` acts on Fourier coefficients. -/
theorem inner_cutP (S : Finset (Mode d)) (Ψ : L2 d L (n + 1)) (K : Fin (n + 1) → Mode d) :
    ⟪A.planeBasis d L (n + 1) K, cutP S Ψ⟫_ℂ =
      if K 0 ∈ S then ⟪A.planeBasis d L (n + 1) K, Ψ⟫_ℂ else 0 := by
  have h : ∀ k, ⟪A.planeBasis d L (n + 1) K, ins 0 (pw L k) (contr (pw L k) Ψ)⟫_ℂ =
      if K 0 = k then ⟪A.planeBasis d L (n + 1) K, Ψ⟫_ℂ else 0 := by
    intro k
    rw [planeBasis_eq_ins 0 K, inner_ins, orthonormal_iff_ite.1 (orthonormal_pw (d := d) (L := L))]
    split_ifs with hk
    · rw [one_mul, ← hk, contr, ContinuousLinearMap.adjoint_inner_right]
    · rw [zero_mul]
  rw [cutP_apply, inner_sum, Finset.sum_congr rfl fun k _ => h k, Finset.sum_ite_eq]

/-- The projection does not increase the norm. -/
theorem norm_cutP_le (S : Finset (Mode d)) (Ψ : L2 d L (n + 1)) : ‖cutP S Ψ‖ ≤ ‖Ψ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  refine hasSum_le (fun K => ?_) ((A.planeBasis d L (n + 1)).hasSum_norm_inner_sq _)
    ((A.planeBasis d L (n + 1)).hasSum_norm_inner_sq _)
  rw [inner_cutP]
  split_ifs
  · exact le_rfl
  · simp

/-- The projections converge strongly to the identity. -/
theorem tendsto_cutP (Ψ : L2 d L (n + 1)) :
    Tendsto (fun S : Finset (Mode d) => cutP S Ψ) atTop (𝓝 Ψ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun S : Finset (Mode d) => ‖cutP S Ψ - Ψ‖ ^ 2) atTop (𝓝 0) := by
    have h2 : ∀ S : Finset (Mode d), ‖cutP S Ψ - Ψ‖ ^ 2 =
        ∑' K : Fin (n + 1) → Mode d,
          if K 0 ∈ S then 0 else ‖⟪A.planeBasis d L (n + 1) K, Ψ⟫_ℂ‖ ^ 2 := by
      intro S
      rw [← ((A.planeBasis d L (n + 1)).hasSum_norm_inner_sq _).tsum_eq]
      refine tsum_congr fun K => ?_
      rw [inner_sub_right, inner_cutP]
      split_ifs <;> simp
    simp_rw [h2]
    have h3 := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter (Finset (Mode d))))
      (f := fun S (K : Fin (n + 1) → Mode d) =>
        if K 0 ∈ S then (0 : ℝ) else ‖⟪A.planeBasis d L (n + 1) K, Ψ⟫_ℂ‖ ^ 2)
      (g := fun _ => 0) ((A.planeBasis d L (n + 1)).hasSum_norm_inner_sq Ψ).summable
      (fun K => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop {K 0}] with S hS
        rw [ite_eq_left (hS (Finset.mem_singleton_self _))]))
      (Eventually.of_forall fun S K => by
        split_ifs
        · simp
        · simp)
    simpa using h3
  have h4 := h1.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h4

/-- Insertion of a function multiplies the norms. -/
theorem norm_ins (j : Fin (n + 1)) (f : H1 d L) (φ : L2 d L n) : ‖ins j f φ‖ = ‖f‖ * ‖φ‖ := by
  have h := inner_ins j f f φ φ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    ← mul_pow] at h
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  exact_mod_cast h

/-- A bound for the matrix elements of `pairOp`. -/
theorem norm_inner_pairOp_le (W : Interaction d R) (f : H1 d L) (Φ : L2 d L (n + 1))
    (Ψ : L2 d L (n + 2)) :
    ‖⟪Φ, pairOp W f Ψ⟫_ℂ‖ ≤
      ‖(C.mulOp (potF W 0) : L2 d L (n + 2) →L[ℂ] L2 d L (n + 2))‖ * ‖f‖ * ‖Φ‖ * ‖Ψ‖ := by
  rw [inner_pairOp]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_ins]
  calc ‖f‖ * ‖Φ‖ * ‖C.mulOp (potF W 0) Ψ‖
      ≤ ‖f‖ * ‖Φ‖ * (‖(C.mulOp (potF W 0) : L2 d L (n + 2) →L[ℂ] L2 d L (n + 2))‖ * ‖Ψ‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

/-- `a(δ_z)` on a sector vector. -/
theorem coe_annS_dl (S : Finset (Mode d)) (z : Torus d L) (Ψ : sector d L (n + 1)) :
    (annS n (dl S z) Ψ : L2 d L n) = ∑ k ∈ S, (planeWave1 L k z * (Real.sqrt (n + 1) : ℂ)) •
      contr (pw L k) (Ψ : L2 d L (n + 1)) := by
  rw [coe_annS, contr_dl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, mul_comm]

/-- The cut-off integral with one point mass, exact formula. -/
theorem integral_pair_dl (W : Interaction d R) (S : Finset (Mode d)) (f u : H1 d L)
    (Ξ : sector d L n) (Ψ : sector d L (n + 2)) :
    ∫ z, conj (u z) * ⟪(lp.single 2 n Ξ : Fock d L),
      annihilation (wz W z f) (annihilation (dl S z) (lp.single 2 (n + 2) Ψ))⟫_ℂ =
    (Real.sqrt (n + 1) : ℂ) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) *
      ⟪ins 0 u (Ξ : L2 d L n), pairOp W f (cutP S (Ψ : L2 d L (n + 2)))⟫_ℂ := by
  have h1 : ∀ᵐ z : Torus d L, conj (u z) * ⟪(lp.single 2 n Ξ : Fock d L),
      annihilation (wz W z f) (annihilation (dl S z) (lp.single 2 (n + 2) Ψ))⟫_ℂ =
      ∑ k ∈ S, ((Real.sqrt (n + 1) : ℂ) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ)) *
        (conj (u z) * pw L k z * ⟪(Ξ : L2 d L n),
          contr (wz W z f) (contr (pw L k) (Ψ : L2 d L (n + 2)))⟫_ℂ) := by
    have h2 : ∀ᵐ z : Torus d L, ∀ k : Mode d, pw L k z = planeWave1 L k z :=
      ae_all_iff.2 fun k => (memLp_planeWave1 k).coeFn_toLp
    filter_upwards [h2] with z hz
    rw [annihilation_single_succ, annihilation_single_succ, inner_single, lp.single_apply_self,
      Submodule.coe_inner, coe_annS, coe_annS_dl, map_sum, Finset.smul_sum, inner_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, inner_smul_right, inner_smul_right, hz k]
    ring
  rw [integral_congr_ae h1, integral_finsetSum _ fun k _ =>
    (inner_ins_pairOp W f u (pw L k) (Ξ : L2 d L n) _).1.const_mul _, cutP_apply, map_sum,
    inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, (inner_ins_pairOp W f u (pw L k) (Ξ : L2 d L n) _).2]

/-- The cut-off integral with two point masses, exact formula. -/
theorem integral_third_dl (W : Interaction d R) (S : Finset (Mode d)) (f : H1 d L)
    (Φ : sector d L (n + 1)) (Ψ : sector d L (n + 2)) :
    ∫ z, ⟪annihilation (dl S z) (lp.single 2 (n + 1) Φ : Fock d L),
      annihilation (wz W z f) (annihilation (dl S z) (lp.single 2 (n + 2) Ψ))⟫_ℂ =
    ((n : ℂ) + 1) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) *
      ⟪cutP S (Φ : L2 d L (n + 1)), pairOp W f (cutP S (Ψ : L2 d L (n + 2)))⟫_ℂ := by
  have h1 : ∀ᵐ z : Torus d L, ⟪annihilation (dl S z) (lp.single 2 (n + 1) Φ : Fock d L),
      annihilation (wz W z f) (annihilation (dl S z) (lp.single 2 (n + 2) Ψ))⟫_ℂ =
      ∑ l ∈ S, ∑ k ∈ S, (((n : ℂ) + 1) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ)) *
        (conj (pw L l z) * pw L k z * ⟪contr (pw L l) (Φ : L2 d L (n + 1)),
          contr (wz W z f) (contr (pw L k) (Ψ : L2 d L (n + 2)))⟫_ℂ) := by
    have h2 : ∀ᵐ z : Torus d L, ∀ k : Mode d, pw L k z = planeWave1 L k z :=
      ae_all_iff.2 fun k => (memLp_planeWave1 k).coeFn_toLp
    filter_upwards [h2] with z hz
    rw [annihilation_single_succ, annihilation_single_succ, annihilation_single_succ, inner_single,
      lp.single_apply_self, Submodule.coe_inner, coe_annS _ (annS _ _ _), coe_annS_dl, coe_annS_dl,
      map_sum, Finset.smul_sum, sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_right, hz k, hz l, map_mul,
      Complex.conj_ofReal]
    linear_combination (conj (planeWave1 L l z) * planeWave1 L k z *
      (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) * ⟪contr (pw L l) (Φ : L2 d L (n + 1)),
          contr (wz W z f) (contr (pw L k) (Ψ : L2 d L (n + 2)))⟫_ℂ) * sqrt_mul n
  have hi := fun (l k : Mode d) => (inner_ins_pairOp W f (pw L l) (pw L k)
    (contr (pw L l) (Φ : L2 d L (n + 1))) (contr (pw L k) (Ψ : L2 d L (n + 2))))
  rw [integral_congr_ae h1, integral_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun k _ => (hi l k).1.const_mul _, cutP_apply, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun k _ => (hi l k).1.const_mul _, cutP_apply, map_sum, inner_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, (hi l k).2]

end NYMomentum.E

end
