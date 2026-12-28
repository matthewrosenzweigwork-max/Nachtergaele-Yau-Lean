module

public import NYMomentum.Lib.C.Compact
public import NYMomentum.Lib.C.NegExp
public import NYMomentum.Lib.C.Peierls
public import NYMomentum.Lib.D.Jets
public import NYMomentum.Lib.G.Gibbs
public import NYMomentum.Lib.G.LPairMain
public import NYMomentum.Lib.G.OneBody
public import NYMomentum.Lib.G.SectorInfinite
public import NYMomentum.Support.IsSelfAdjointLocalK

/-!
# `t:main`(ii) (tex 880-915)

If every eigenvector of `K_n`, `n ≥ 2`, had an analytic representative, the elimination of the derivatives
and `l:pair` would give a vanishing jet determinant, contrary to `l:jets`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- The eliminated equation (tex 905-912). -/
theorem eliminated (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) {κ : Type*}
    [Fintype κ] {ψ : κ → sector d L n} {lam : κ → ℝ}
    (hψ : ∀ r, (ψ r, (lam r : ℂ) • ψ r) ∈ (localK W m n).graph) {f a : κ → Config d L n → ℂ}
    {Q : Config d L n → ℂ} (hf : ∀ r, IsAnalytic (f r))
    (hψf : ∀ r, ((ψ r : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] f r)
    (ha : ∀ r, IsAnalytic (a r)) (hQ : IsAnalytic Q) (h0 : ∑ r, a r * f r = Q)
    (h1 : ∀ j i, ∑ r, a r * dT j i (f r) = 0)
    (h2 : ∀ j, ∑ r, a r * ∑ i, dT j i (dT j i (f r)) = 0)
    (φ : Config d L n → ℂ) (hφ : φ ∈ Test d L n) :
    ∑ j, (oneBodyDist m).toFun ⟨marginal j (Q * φ), marginal_mem j (mul_mem_test hQ hφ)⟩
      + ∫ X, ((∑ i, ∑ j ∈ Finset.Ioi i,
          (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) : ℝ) : ℂ) * (Q X * φ X) =
      ∫ X, (∑ r, (lam r : ℂ) • (a r * f r)) X * φ X := by
  have tf := fun r => an_mem_test (hf r)
  have ta := fun r => an_mem_test (ha r)
  have tQ := an_mem_test hQ
  have tQφ := mul_mem_test' tQ hφ
  have tp := fun r => mul_mem_test' hφ (ta r)
  -- derivatives of the two sums
  have dQ : ∀ j i, dT j i Q = ∑ r, dT j i (a r) * f r := fun j i => by
    rw [← h0, dT_sum _ fun r => mul_mem_test' (ta r) (tf r)]
    simp only [dT_mul (ta _) (tf _), Finset.sum_add_distrib, h1, add_zero]
  have d2 : ∀ j i, ∑ r, dT j i (a r) * dT j i (f r) = -∑ r, a r * dT j i (dT j i (f r)) :=
    fun j i => by
      have h := congrArg (dT j i) (h1 j i)
      rw [dT_sum _ fun r => mul_mem_test' (ta r) (dT_mem_test (tf r) j i)] at h
      simp only [dT_mul (ta _) (dT_mem_test (tf _) j i), Finset.sum_add_distrib] at h
      have hz : dT j i (0 : Config d L n → ℂ) = 0 := by funext X; simp [dT]
      rw [hz] at h
      exact eq_neg_of_add_eq_zero_left h
  have h2' : ∀ X j, ∑ i, ∑ r, dT j i (a r) X * dT j i (f r) X = 0 := fun X j => by
    have e1 : ∀ i, ∑ r, dT j i (a r) X * dT j i (f r) X =
        -∑ r, a r X * dT j i (dT j i (f r)) X := fun i => by
      simpa [Finset.sum_apply] using congrFun (d2 j i) X
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_neg_distrib, Finset.sum_comm]
    have e2 := congrFun (h2 j) X
    simp only [Finset.sum_apply, Pi.mul_apply, Finset.mul_sum, Pi.zero_apply] at e2
    rw [e2, neg_zero]
  -- the weak equations
  have hw : ∀ r, ∫ X, biDens W m X ((φ * a r) X) (f r X) (fun j i => dT j i (φ * a r) X)
      (fun j i => dT j i (f r) X) = (lam r : ℂ) * ∫ X, (φ * a r) X * f r X := fun r =>
    integral_biDens hβ W m (hψ r) (tf r) (hψf r) (tp r)
  have hR : ∫ X, (∑ r, (lam r : ℂ) • (a r * f r)) X * φ X =
      ∑ r, ∫ X, biDens W m X ((φ * a r) X) (f r X) (fun j i => dT j i (φ * a r) X)
        (fun j i => dT j i (f r) X) := by
    have hi : ∀ r, Integrable fun X => (lam r : ℂ) * ((φ * a r) X * f r X) := fun r =>
      (integrable_of_continuous
        ((continuous_of_mem_test (tp r)).mul (continuous_of_mem_test (tf r)))).const_mul _
    simp only [hw, ← integral_const_mul]
    rw [← integral_finsetSum _ fun r _ => hi r]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  have cQφ := continuous_of_mem_test tQφ
  have hq : ∀ j, Integrable fun X : Config d L n =>
      (∑ i, (-(Complex.I / 2)) * (((m.ξ (X j)).ofLp i : ℂ) * dT j i (Q * φ) X)) -
        (m.ζ (X j) : ℂ) * (Q * φ) X := fun j =>
    (integrable_finsetSum _ fun i _ => (integrable_bdd_mul (memLp_xi m j i)
      (continuous_of_mem_test (dT_mem_test tQφ j i))).const_mul _).sub
      (integrable_bdd_mul (memLp_zeta m j) cQφ)
  have hq' : ∀ j, (oneBodyDist m).toFun ⟨marginal j (Q * φ), marginal_mem j (mul_mem_test hQ hφ)⟩ =
      ∫ X, ((∑ i, (-(Complex.I / 2)) * (((m.ξ (X j)).ofLp i : ℂ) * dT j i (Q * φ) X)) -
        (m.ζ (X j) : ℂ) * (Q * φ) X) := fun j => oneBody_marginal m j tQφ _
  have hU : Integrable fun X : Config d L n => ((∑ i, ∑ j ∈ Finset.Ioi i,
      (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) : ℝ) : ℂ) * (Q X * φ X) :=
    integrable_bdd_mul (memLp_pair W m) cQφ
  rw [hR, ← integral_finsetSum _ fun r _ => integrable_biDens W m (tp r) (tf r),
    Finset.sum_congr rfl fun j _ => hq' j, ← integral_finsetSum _ fun j _ => hq j,
    ← integral_add (integrable_finsetSum _ fun j _ => hq j) hU]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have h3 := sum_biDens W m X (φ X) (Q X) (fun j i => dT j i φ X) (fun r => a r X)
    (fun r => f r X) (fun r j i => dT j i (a r) X) (fun r j i => dT j i (f r) X)
    (by simpa [Finset.sum_apply] using congrFun h0 X)
    (fun j i => by simpa [Finset.sum_apply] using congrFun (h1 j i) X) (h2' X)
  have h4 : ∀ j i, dT j i (Q * φ) X = dT j i φ X * Q X + φ X * ∑ r, dT j i (a r) X * f r X :=
    fun j i => by
      rw [dT_mul tQ hφ, dQ]
      simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply]
      ring
  simp only [h4, dT_mul hφ (ta _)]
  exact h3.symm

/-- Not all eigenvectors of `K_n`, `n ≥ 2`, have analytic representatives. -/
theorem not_forall_isAnalytic (hβ : 0 < βs) (W : Interaction d R) (hW : Standing W L)
    (hn : 2 ≤ n) (m : Multipliers d L βs) (b : HilbertBasis ℕ ℂ (sector d L n)) (lam : ℕ → ℝ)
    (hb : ∀ k, (b k, (lam k : ℂ) • b k) ∈ (localK W m n).graph) :
    ¬ ∀ k, ∃ f : Config d L n → ℂ, IsAnalytic f ∧
      ((b k : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] f := by
  intro h
  choose f hf hbf using h
  obtain ⟨k, x, hx⟩ := D.exists_det_jet_ne_zero hW.dim b f hf hbf
  obtain ⟨a, Q, ha, hQ, hQ0, h0, h1, h2⟩ := exists_cofactors (fun r => hf (k r)) hx
  exact hQ0 (lPair hβ W hW hn m (oneBodyDist m) Q _ hQ
    (isAnalytic_sum _ fun r _ => an_const_smul (an_mul (ha r) (hf (k r))) (lam (k r) : ℂ))
    (eliminated hβ W m (fun r => hb (k r)) (fun r => hf (k r)) (fun r => hbf (k r)) ha hQ h0 h1 h2))

/-- An eigenbasis of `K_n` indexed by the natural numbers. -/
theorem exists_eigenbasis_localK (hβ : 0 < βs) (W : Interaction d R) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (m : Multipliers d L βs) : ∃ (b : HilbertBasis ℕ ℂ (sector d L n)) (lam : ℕ → ℝ),
      ∀ k, ∃ hk : b k ∈ (localK W m n).domain, localK W m n ⟨b k, hk⟩ = (lam k : ℂ) • b k := by
  have hc : (localK W m n).HasCompactResolvent := by
    rw [C.localK_eq_formOp]; exact C.hasCompactResolvent_formOp hβ W m n
  obtain ⟨κ, b, lam, hb⟩ := (isSelfAdjoint_localK hβ W m n)
    |>.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  have h1 : Countable κ := hc.countable_of_eigenbasis b hb
  have h2 : Infinite κ := infinite_of_hilbertBasis hd hn b
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := κ)
  refine ⟨b.reindex e.symm, lam ∘ e, fun k => ?_⟩
  simp only [HilbertBasis.reindex_apply, Equiv.symm_symm, Function.comp_apply]
  exact hb (e k)

/-- `t:main`(ii), for a state with a block proportional to `e^{-K_n}`. -/
theorem M_eq_top_of_block (hβ : 0 < βs) (W : Interaction d R) (hW : Standing W L)
    (m : Multipliers d L βs) (Γ : DensityMatrix d L) (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {B : sector d L n →L[ℂ] sector d L n}
    (hB : IsNegExp (localK W m n) (isSelfAdjoint_localK hβ W m n) B)
    (hblock : block n Γ.op = (c : ℂ) • B) {a : ℝ} (ha : 0 < a) : Γ.M a = ∞ := by
  by_contra hfin
  obtain ⟨b, lam, hb⟩ := exists_eigenbasis_localK hβ W hW.dim (by omega : 1 ≤ n) m
  obtain ⟨C₀, hC₀, -⟩ := C.exists_trace_bound hβ W m n (isSelfAdjoint_localK hβ W m n)
  have h1 : ∀ k, block n Γ.op (b k) = ((c * Real.exp (-lam k) : ℝ) : ℂ) • b k := fun k => by
    obtain ⟨hk, hk'⟩ := hb k
    rw [hblock, smul_apply, C.isNegExp_apply_eigenvector _ hC₀ hB hk hk', smul_smul,
      Complex.ofReal_mul]
  have h2 : ∀ k, expNormSq a (b k : L2 d L n) ≠ ∞ := fun k => by
    have h3 := moment_le Γ a (U := .id ℂ _) (V := .id ℂ _) (fun _ _ => rfl)
      (fun φ χ => (inner_block Γ.op φ χ).symm) b (fun k => c * Real.exp (-lam k))
      (fun k => (mul_pos hc (Real.exp_pos _)).le) h1 k
    have h4 := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h3
    intro h5
    rw [ContinuousLinearMap.id_apply, h5, ENNReal.mul_top (by
      simpa using mul_pos hc (Real.exp_pos (-lam k)))] at h4
    exact h4 rfl
  refine not_forall_isAnalytic hβ W hW hn m b lam (fun k => ?_) fun k =>
    exists_isAnalytic_of_expNormSq (by omega) ha (h2 k)
  obtain ⟨hk, hk'⟩ := hb k
  exact (LinearPMap.mem_graph_iff _).2 ⟨⟨b k, hk⟩, rfl, hk'⟩

/-- `t:main`(ii). -/
theorem M_eq_top_of_localGibbs (hβ : 0 < βs) (W : Interaction d R) (hW : Standing W L)
    (m : Multipliers d L βs) (Γ : DensityMatrix d L)
    (h : IsGrandCanonical (localK W m) (isSelfAdjoint_localK hβ W m) Γ ∨
      ∃ N ≥ 2, IsCanonical (localK W m) (isSelfAdjoint_localK hβ W m) N Γ)
    {a : ℝ} (ha : 0 < a) : Γ.M a = ∞ := by
  rcases h with h | ⟨N, hN, h⟩
  · obtain ⟨c, B, hc, hB, hblock⟩ := block_grandCanonical h 2
    exact M_eq_top_of_block hβ W hW m Γ le_rfl hc hB hblock ha
  · obtain ⟨c, B, hc, hB, hblock⟩ := block_canonical h
    exact M_eq_top_of_block hβ W hW m Γ hN hc hB hblock ha

/-- `c:NY`, last sentence: the Gaussian moment of a local Gibbs state is infinite. -/
theorem gaussian_eq_top_of_localGibbs (hβ : 0 < βs) (W : Interaction 3 R) (hI : AssumptionI W)
    (hL : 2 * R < L) (m : Multipliers 3 L βs) (Γ : DensityMatrix 3 L)
    (h : IsGrandCanonical (localK W m) (isSelfAdjoint_localK hβ W m) Γ) {c : ℝ} (hc : 0 < c) :
    Γ.gaussian c = ∞ := by
  by_contra hfin
  have h1 := M_le_gaussian Γ hc 1
  rw [M_eq_top_of_localGibbs hβ W (standing_of_assumptionI W hI hL) m Γ (.inl h) one_pos] at h1
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin (top_le_iff.1 h1)

end NYMomentum.G

end
