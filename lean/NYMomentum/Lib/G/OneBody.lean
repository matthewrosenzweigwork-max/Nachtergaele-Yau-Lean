module

public import NYMomentum.Defs.Dist
public import NYMomentum.Lib.C.FormOperator
public import NYMomentum.Lib.G.JetSystem
public import NYMomentum.Lib.G.Push

/-!
# The one-body distribution (tex 905-912)

The one-body part `q = -(i/2) ξ·∇ - ζ` of the eliminated equation is a distribution of order one on
`Λ`, and its values on marginals are integrals over `Λⁿ`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- Integration against a bounded function. -/
@[expose] noncomputable def intL {g : Config d L n → ℂ} (hg : MemLp g ∞ volume) :
    Test d L n →ₗ[ℂ] ℂ where
  toFun φ := ∫ X, g X * φ.1 X
  map_add' φ χ := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun X => ?_))
      (integral_add (integrable_bdd_mul hg (continuous_of_mem_test φ.2))
        (integrable_bdd_mul hg (continuous_of_mem_test χ.2)))
    exact mul_add _ _ _
  map_smul' c φ := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun X => ?_))
      (integral_const_mul c _)
    exact mul_left_comm _ _ _

/-- The bound of order zero. -/
theorem intL_bound {g : Config d L n → ℂ} (hg : MemLp g ∞ volume) (φ : Test d L n) {S : ℝ}
    (hS : ∀ X, ‖φ.1 X‖ ≤ S) : ‖intL hg φ‖ ≤ (∫ X, ‖g X‖) * S := by
  have hi : Integrable g := by
    simpa using integrable_bdd_mul hg (continuous_const (y := (1 : ℂ)))
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.norm.mul_const S) (Eventually.of_forall fun X => ?_)
  rw [norm_mul]
  gcongr
  exact hS X

/-- `ξ_i` at particle `j` is bounded. -/
theorem memLp_xi (m : Multipliers d L βs) (j : Fin n) (i : Fin d) :
    MemLp (fun X : Config d L n => ((m.ξ (X j)).ofLp i : ℂ)) ∞ volume := C.bddMeas_symX m j i

/-- `ζ` at particle `j` is bounded. -/
theorem memLp_zeta (m : Multipliers d L βs) (j : Fin n) :
    MemLp (fun X : Config d L n => (m.ζ (X j) : ℂ)) ∞ volume := C.bddMeas_symZ m j

/-- `β` at particle `j` is bounded. -/
theorem memLp_beta (m : Multipliers d L βs) (j : Fin n) :
    MemLp (fun X : Config d L n => (m.β (X j) : ℂ)) ∞ volume := C.bddMeas_symB m j

/-- The weighted pair interaction is bounded. -/
theorem memLp_pair (W : Interaction d R) (m : Multipliers d L βs) :
    MemLp (fun X : Config d L n => ((∑ i, ∑ j ∈ Finset.Ioi i,
      (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) : ℝ) : ℂ)) ∞ volume :=
  C.bddMeas_symV W m

/-- The one-body functional `q`. -/
@[expose] noncomputable def oneBody (m : Multipliers d L βs) : Test d L 1 →ₗ[ℂ] ℂ :=
  (∑ i, (-(Complex.I / 2)) • (intL (memLp_xi m 0 i)) ∘ₗ dTL 0 i) - intL (memLp_zeta m 0)

/-- The one-body functional is a distribution of order one. -/
theorem oneBody_bound (m : Multipliers d L βs) : ∃ (N : ℕ) (K : ℝ), ∀ φ : Test d L 1, ∀ S : ℝ,
    (∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (lift φ.1) x‖ ≤ S) → ‖oneBody m φ‖ ≤ K * S := by
  refine ⟨1, (∑ i, (1 / 2) * ∫ X : Config d L 1, ‖((m.ξ (X 0)).ofLp i : ℂ)‖) +
    ∫ X : Config d L 1, ‖(m.ζ (X 0) : ℂ)‖, fun φ S hS => ?_⟩
  have h0 : ∀ X, ‖φ.1 X‖ ≤ S := fun X => by
    obtain ⟨x, rfl⟩ := (D.isOpenQuotientMap_cover d L 1).surjective X
    have h := hS 0 zero_le_one x
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  have h1 : ∀ i X, ‖(dTL 0 i φ).1 X‖ ≤ S := fun i X => by
    obtain ⟨x, rfl⟩ := (D.isOpenQuotientMap_cover d L 1).surjective X
    have h2 := hS 1 le_rfl x
    rw [norm_iteratedFDeriv_one] at h2
    change ‖lift (dT 0 i φ.1) x‖ ≤ S
    rw [lift_dT_apply φ.2]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h3 : ‖uvec (0 : Fin 1) i‖ = 1 := by simp [uvec, Pi.norm_single]
    rwa [h3, mul_one]
  rw [oneBody, LinearMap.sub_apply, add_mul, LinearMap.sum_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (intL_bound _ φ h0))
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [LinearMap.smul_apply, LinearMap.comp_apply, norm_smul, mul_assoc]
  have h4 : ‖-(Complex.I / 2)‖ = 1 / 2 := by simp
  rw [h4]
  gcongr
  exact intL_bound _ _ (h1 i)

/-- The one-body distribution. -/
@[expose] noncomputable def oneBodyDist (m : Multipliers d L βs) : Dist d L 1 where
  toFun := oneBody m
  bound := oneBody_bound m

/-- The one-body distribution on a marginal. -/
theorem oneBody_marginal (m : Multipliers d L βs) (j : Fin n) {Φ : Config d L n → ℂ}
    (hΦ : Φ ∈ Test d L n) (hM : marginal j Φ ∈ Test d L 1) :
    oneBody m ⟨marginal j Φ, hM⟩ =
      ∫ X, ((∑ i, (-(Complex.I / 2)) * (((m.ξ (X j)).ofLp i : ℂ) * dT j i Φ X)) -
        (m.ζ (X j) : ℂ) * Φ X) := by
  have hι : Function.Injective (fun _ : Fin 1 => j) := Function.injective_of_subsingleton _
  have hc := continuous_of_mem_test hΦ
  have hcd := fun i => continuous_of_mem_test (dT_mem_test hΦ j i)
  have hx := fun i => integrable_bdd_mul (memLp_xi m j i) (hcd i)
  have hz := integrable_bdd_mul (memLp_zeta m j) hc
  have h1 : ∀ i, intL (memLp_xi m (0 : Fin 1) i) (dTL 0 i ⟨marginal j Φ, hM⟩) =
      ∫ X, ((m.ξ (X j)).ofLp i : ℂ) * dT j i Φ X := fun i => by
    change ∫ x : Config d L 1, ((m.ξ (x 0)).ofLp i : ℂ) * dT 0 i (marginal j Φ) x = _
    rw [marginal_eq_push, dT_push hι hΦ]
    exact integral_mul_push hι (fun x : Config d L 1 => ((m.ξ (x 0)).ofLp i : ℂ)) _ (hx i)
  have h2 : intL (memLp_zeta m (0 : Fin 1)) ⟨marginal j Φ, hM⟩ =
      ∫ X, (m.ζ (X j) : ℂ) * Φ X := by
    change ∫ x : Config d L 1, (m.ζ (x 0) : ℂ) * marginal j Φ x = _
    rw [marginal_eq_push]
    exact integral_mul_push hι (fun x : Config d L 1 => (m.ζ (x 0) : ℂ)) _ hz
  rw [integral_sub (integrable_finsetSum _ fun i _ => (hx i).const_mul _) hz,
    integral_finsetSum _ fun i _ => (hx i).const_mul _, oneBody, LinearMap.sub_apply,
    LinearMap.sum_apply, h2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, h1, integral_const_mul, smul_eq_mul]

/-- The integrand of the weak equation is integrable for smooth functions. -/
theorem integrable_biDens (W : Interaction d R) (m : Multipliers d L βs)
    {p f : Config d L n → ℂ} (hp : p ∈ Test d L n) (hf : f ∈ Test d L n) :
    Integrable fun X => biDens W m X (p X) (f X) (fun j i => dT j i p X) (fun j i => dT j i f X) := by
  have cp := continuous_of_mem_test hp
  have cf := continuous_of_mem_test hf
  have cdp := fun j i => continuous_of_mem_test (dT_mem_test hp j i)
  have cdf := fun j i => continuous_of_mem_test (dT_mem_test hf j i)
  unfold biDens
  refine ((Integrable.add ?_ ?_).sub ?_).add ?_
  · exact (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
      integrable_bdd_mul (memLp_beta m j) ((cdp j i).mul (cdf j i))).const_mul _
  · exact (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
      integrable_bdd_mul (memLp_xi m j i) ((cp.mul (cdf j i)).sub ((cdp j i).mul cf))).const_mul _
  · exact integrable_finsetSum _ fun j _ => integrable_bdd_mul (memLp_zeta m j) (cp.mul cf)
  · exact integrable_bdd_mul (memLp_pair W m) (cp.mul cf)

end NYMomentum.G

end
