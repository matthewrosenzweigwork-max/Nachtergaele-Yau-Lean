module

public import NYMomentum.Lib.G.OneBody
public import NYMomentum.Lib.I.PullThrough

/-!
# Analytic products of the multipliers (tex 2598-2625)

If all eigenfunctions of `K_1` are real analytic, there is an analytic function `E ≢ 0` such that
`E β`, `E ξ_i` and `E ζ` have analytic representatives.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

open G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {βs : ℝ}

/-- A bounded function is determined by its integrals against `E φ`. -/
theorem ae_mul_eq_of_test {g E F : Config d L 1 → ℂ} (hg : MemLp g ∞ volume) (hE : Continuous E)
    (hF : Continuous F) (h : ∀ φ ∈ Test d L 1, ∫ X, g X * (E X * φ X) = ∫ X, F X * φ X) :
    ∀ᵐ X, g X * E X = F X := by
  have hE' : MemLp E ∞ volume := hE.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF' : MemLp F 2 volume := hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : MemLp (fun X => g X * E X) 2 volume := by
    have h3 : MemLp (fun X => g X * E X) ∞ volume := MemLp.fun_mul hg hE'
    exact h3.mono_exponent le_top
  have h2 := ae_eq_zero_of_integral_test (h1.sub hF') fun φ hφ => ?_
  · filter_upwards [h2] with X hX
    exact sub_eq_zero.1 hX
  · have hc := continuous_of_mem_test hφ
    have i1 : Integrable fun X => g X * (E X * φ X) := integrable_bdd_mul hg (hE.mul hc)
    have i2 : Integrable fun X => F X * φ X := integrable_of_continuous (hF.mul hc)
    have h3 : ∫ X, (g X * (E X * φ X) - F X * φ X) = 0 := by
      rw [integral_sub i1 i2, h φ hφ, sub_self]
    rw [← h3]
    refine integral_congr_ae (.of_forall fun X => ?_)
    change (g X * E X - F X) * φ X = _
    ring

/-- The sum of the weak equations with test functions `p_r`, whose combinations with the jets of
`f_r` are `P₀`, `P_i` and `PΔ`. -/
theorem integral_elim (m : Multipliers d L βs) {κ : Type*} [Fintype κ]
    {f p : κ → Config d L 1 → ℂ} (hf : ∀ r, f r ∈ Test d L 1) (hp : ∀ r, p r ∈ Test d L 1)
    {lam : κ → ℂ}
    (heq : ∀ r, ∫ X, biDens (freeInteraction d) m X (p r X) (f r X) (fun j i => dT j i (p r) X)
      (fun j i => dT j i (f r) X) = lam r * ∫ X, p r X * f r X)
    {P₀ PΔ : Config d L 1 → ℂ} {P : Fin d → Config d L 1 → ℂ}
    (h0 : ∑ r, p r * f r = P₀) (h1 : ∀ i, ∑ r, p r * dT 0 i (f r) = P i)
    (h2 : ∑ r, p r * ∑ i, dT 0 i (dT 0 i (f r)) = PΔ) :
    ∫ X, ((1 / 2 : ℂ) * ((m.β (X 0) : ℂ) * (∑ i, dT 0 i (P i) X - PΔ X)) +
      (Complex.I / 2) * ∑ i, ((m.ξ (X 0)).ofLp i : ℂ) * (2 * P i X - dT 0 i P₀ X) -
        (m.ζ (X 0) : ℂ) * P₀ X) = ∫ X, ∑ r, lam r * (p r X * f r X) := by
  have hint (r : κ) := integrable_biDens (freeInteraction d) m (hp r) (hf r)
  have hint2 (r : κ) : Integrable fun X => p r X * f r X :=
    integrable_of_continuous ((continuous_of_mem_test (hp r)).mul (continuous_of_mem_test (hf r)))
  rw [integral_finsetSum _ fun r _ => (hint2 r).const_mul _]
  simp only [integral_const_mul]
  rw [← Finset.sum_congr rfl fun r _ => heq r, ← integral_finsetSum _ fun r _ => hint r]
  refine integral_congr_ae (.of_forall fun X => ?_)
  have hdf (r : κ) (i : Fin d) := dT_mem_test (hf r) 0 i
  have e0 : ∑ r, p r X * f r X = P₀ X := by rw [← h0, Finset.sum_apply]; rfl
  have e1 (i : Fin d) : ∑ r, p r X * dT 0 i (f r) X = P i X := by
    rw [← h1, Finset.sum_apply]; rfl
  have e2 : ∑ i, ∑ r, p r X * dT 0 i (dT 0 i (f r)) X = PΔ X := by
    rw [← h2, Finset.sum_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pi.mul_apply, Finset.sum_apply, Finset.mul_sum]
  have e3 (i : Fin d) : ∑ r, dT 0 i (p r) X * f r X = dT 0 i P₀ X - P i X := by
    rw [← h0, dT_sum _ (fun r => mul_mem_test' (hp r) (hf r)), Finset.sum_apply, ← e1,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [dT_mul (hp r) (hf r)]
    simp only [Pi.add_apply, Pi.mul_apply]; ring
  have e4 (i : Fin d) : ∑ r, dT 0 i (p r) X * dT 0 i (f r) X =
      dT 0 i (P i) X - ∑ r, p r X * dT 0 i (dT 0 i (f r)) X := by
    rw [← h1, dT_sum _ (fun r => mul_mem_test' (hp r) (hdf r i)), Finset.sum_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [dT_mul (hp r) (hdf r i)]
    simp only [Pi.add_apply, Pi.mul_apply]; ring
  have hpair : (∑ i, ∑ j ∈ Finset.Ioi i,
      (m.β (X i) + m.β (X j)) / 2 * (freeInteraction d).periodic L (X i - X j) : ℝ) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [periodic_free, mul_zero]
  simp only [biDens, hpair, Complex.ofReal_zero, zero_mul, add_zero]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, e0]
  congr 1
  congr 1
  · congr 1
    rw [← e2, ← Finset.sum_sub_distrib, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e4, Finset.mul_sum]
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, e1, e3]
    ring

omit [Fact (0 < L)] in
/-- The cofactor combination for any component of the jet. -/
theorem exists_cofactors_all {f : Fin 1 ⊕ (Fin 1 × Fin d) ⊕ Unit → Config d L 1 → ℂ}
    (hf : ∀ r, IsAnalytic (f r)) {x : Fin 1 → Fin d → ℝ}
    (hx : (Matrix.of fun r c => jet (f r) x c).det ≠ 0) :
    ∃ (a : (Fin 1 ⊕ (Fin 1 × Fin d) ⊕ Unit) → (Fin 1 ⊕ (Fin 1 × Fin d) ⊕ Unit) →
        Config d L 1 → ℂ) (Q : Config d L 1 → ℂ),
      (∀ c r, IsAnalytic (a c r)) ∧ IsAnalytic Q ∧ Q ≠ 0 ∧
      ∀ c c', ∑ r, a c r * jetT (f r) c' = if c = c' then Q else 0 := by
  classical
  let N : (Fin 1 ⊕ (Fin 1 × Fin d) ⊕ Unit) → (Fin 1 ⊕ (Fin 1 × Fin d) ⊕ Unit) →
    Config d L 1 → ℂ := fun r c => jetT (f r) c
  have hN : ∀ r c, IsAnalytic (N r c) := fun r c => isAnalytic_jetT (hf r) c
  refine ⟨fun c r X => (Matrix.of fun r c => N r c X).adjugate c r,
    fun X => (Matrix.of fun r c => N r c X).det, fun c r => isAnalytic_adjugate hN c r,
    isAnalytic_det hN, fun h => hx ?_, fun c c' => ?_⟩
  · refine Eq.trans ?_ (congrFun h (D.cover d L 1 x))
    congr 1
    ext r c
    exact (lift_jetT (f r) c x).symm
  · funext X
    have h := congrFun (congrFun (Matrix.adjugate_mul (Matrix.of fun r c => N r c X)) c) c'
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [Finset.sum_apply]
    refine Eq.trans h ?_
    by_cases hc : c = c'
    · subst hc; rw [Matrix.one_apply_eq, mul_one]; simp
    · rw [Matrix.one_apply_ne hc, mul_zero]; simp [hc]

/-- **The analytic products.** -/
theorem exists_products_of_equations (m : Multipliers d L βs)
    {f : Fin 1 ⊕ (Fin 1 × Fin d) ⊕ Unit → Config d L 1 → ℂ} (hf : ∀ r, IsAnalytic (f r))
    {lam : Fin 1 ⊕ (Fin 1 × Fin d) ⊕ Unit → ℂ}
    (heq : ∀ r, ∀ p ∈ Test d L 1, ∫ X, biDens (freeInteraction d) m X (p X) (f r X)
      (fun j i => dT j i p X) (fun j i => dT j i (f r) X) = lam r * ∫ X, p X * f r X)
    {x : Fin 1 → Fin d → ℝ} (hx : (Matrix.of fun r c => jet (f r) x c).det ≠ 0) :
    ∃ (E Fβ Fζ : Config d L 1 → ℂ) (Fξ : Fin d → Config d L 1 → ℂ), IsAnalytic E ∧ E ≠ 0 ∧
      IsAnalytic Fβ ∧ IsAnalytic Fζ ∧ (∀ i, IsAnalytic (Fξ i)) ∧
      (∀ᵐ X : Config d L 1, (m.β (X 0) : ℂ) * E X = Fβ X) ∧
      (∀ᵐ X : Config d L 1, (m.ζ (X 0) : ℂ) * E X = Fζ X) ∧
      ∀ i, ∀ᵐ X : Config d L 1, ((m.ξ (X 0)).ofLp i : ℂ) * E X = Fξ i X := by
  classical
  obtain ⟨a, Q, ha, hQ, hQ0, key⟩ := exists_cofactors_all hf hx
  have tf (r) := an_mem_test (hf r)
  have ta (c r) := an_mem_test (ha c r)
  have tQ := an_mem_test hQ
  -- the right-hand sides
  let S : (Fin 1 ⊕ (Fin 1 × Fin d) ⊕ Unit) → Config d L 1 → ℂ := fun c =>
    ∑ r, lam r • (a c r * f r)
  have hS (c) : IsAnalytic (S c) :=
    isAnalytic_sum _ fun r _ => an_const_smul (an_mul (ha c r) (hf r)) _
  -- the equation for the component `c`, with test function `φ`
  have main (c : Fin 1 ⊕ (Fin 1 × Fin d) ⊕ Unit) (φ : Config d L 1 → ℂ) (hφ : φ ∈ Test d L 1) :
      ∫ X, ((1 / 2 : ℂ) * ((m.β (X 0) : ℂ) *
        (∑ i, dT 0 i (if c = .inr (.inl (0, i)) then φ * Q else 0) X -
          (if c = .inl 0 then φ * Q else 0) X)) +
        (Complex.I / 2) * ∑ i, ((m.ξ (X 0)).ofLp i : ℂ) *
          (2 * (if c = .inr (.inl (0, i)) then φ * Q else 0) X -
            dT 0 i (if c = .inr (.inr ()) then φ * Q else 0) X) -
        (m.ζ (X 0) : ℂ) * (if c = .inr (.inr ()) then φ * Q else 0) X) = ∫ X, S c X * φ X := by
    have hk (c') : ∑ r, φ * a c r * jetT (f r) c' = if c = c' then φ * Q else 0 := by
      simp only [mul_assoc]
      rw [← Finset.mul_sum, key]
      split_ifs <;> simp
    rw [integral_elim m (p := fun r => φ * a c r) (lam := lam) tf
      (fun r => mul_mem_test' hφ (ta c r)) (fun r => heq r _ (mul_mem_test' hφ (ta c r)))
      (hk (.inr (.inr ()))) (fun i => hk (.inr (.inl (0, i)))) (hk (.inl 0))]
    refine integral_congr_ae (.of_forall fun X => ?_)
    simp only [S, Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  have d0 (i : Fin d) : dT 0 i (0 : Config d L 1 → ℂ) = 0 := by
    have := dT_smul (0 : ℂ) tQ 0 i; simpa using this
  -- `β Q`
  obtain ⟨B₁, hB₁, hB₁'⟩ : ∃ B₁ : Config d L 1 → ℂ, IsAnalytic B₁ ∧
      ∀ᵐ X : Config d L 1, (m.β (X 0) : ℂ) * Q X = B₁ X := by
    refine ⟨(-2 : ℂ) • S (.inl 0), an_const_smul (hS _) _, ae_mul_eq_of_test (memLp_beta m 0)
      (an_continuous hQ) (an_continuous (an_const_smul (hS _) _)) fun φ hφ => ?_⟩
    have h := main (.inl 0) φ hφ
    simp only [reduceCtorEq, ite_false, d0, Pi.zero_apply, Finset.sum_const_zero, zero_sub, mul_zero,
      sub_zero, ite_true, add_zero] at h
    have h2 : ∫ X, ((-2 : ℂ) • S (.inl 0)) X * φ X = -2 * ∫ X, S (.inl 0) X * φ X := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun X => by simp [mul_assoc])
    rw [h2, ← h, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun X => ?_)
    simp only [Pi.mul_apply]; ring
  -- `ξ_i Q²`
  have hξ (i : Fin d) : ∃ X₁ : Config d L 1 → ℂ, IsAnalytic X₁ ∧
      ∀ᵐ X : Config d L 1, ((m.ξ (X 0)).ofLp i : ℂ) * (Q * Q) X = X₁ X := by
    have hQB := an_mul hQ hB₁
    set T := Q * S (.inr (.inl (0, i))) + (1 / 2 : ℂ) • dT 0 i (Q * B₁) - B₁ * dT 0 i Q with hTdef
    have hT : IsAnalytic T := an_sub (an_add (an_mul hQ (hS _))
      (an_const_smul (isAnalytic_dT hQB 0 i) _)) (an_mul hB₁ (isAnalytic_dT hQ 0 i))
    refine ⟨(-Complex.I) • T, an_const_smul hT _, ae_mul_eq_of_test (memLp_xi m 0 i)
      (an_continuous (an_mul hQ hQ)) (an_continuous (an_const_smul hT _)) fun φ hφ => ?_⟩
    have hφQ := mul_mem_test' hφ tQ
    have h := main (.inr (.inl (0, i))) (φ * Q) hφQ
    simp only [reduceCtorEq, ite_false, d0, Pi.zero_apply, mul_zero, sub_zero, Sum.inr.injEq,
      Sum.inl.injEq, Prod.mk.injEq, true_and] at h
    have s1 (X : Config d L 1) : ∑ i', dT 0 i' (if i = i' then φ * Q * Q else 0) X =
        dT 0 i (φ * Q * Q) X := by
      rw [Finset.sum_eq_single i (fun b _ hb => by rw [ite_eq_right (Ne.symm hb), d0]; rfl) (by simp),
        ite_eq_left rfl]
    have s2 (X : Config d L 1) : ∑ i', ((m.ξ (X 0)).ofLp i' : ℂ) *
        (2 * (if i = i' then φ * Q * Q else 0) X) = ((m.ξ (X 0)).ofLp i : ℂ) * (2 * (φ * Q * Q) X) := by
      rw [Finset.sum_eq_single i (fun b _ hb => by rw [ite_eq_right (Ne.symm hb)]; simp) (by simp),
        ite_eq_left rfl]
    simp only [s1, s2] at h
    have k1 : ∀ᵐ X : Config d L 1, (m.β (X 0) : ℂ) * dT 0 i (φ * Q * Q) X =
        dT 0 i φ X * (Q * B₁) X + 2 * (B₁ X * dT 0 i Q X * φ X) := by
      filter_upwards [hB₁'] with X hX
      rw [dT_mul hφQ tQ, dT_mul hφ tQ]
      simp only [Pi.add_apply, Pi.mul_apply, ← hX]; ring
    have cφ := continuous_of_mem_test hφ
    have cQ := an_continuous hQ
    have cB := an_continuous hB₁
    have cdφ := continuous_of_mem_test (dT_mem_test hφ 0 i)
    have cdQ := continuous_of_mem_test (dT_mem_test tQ 0 i)
    have cdQB := an_continuous (isAnalytic_dT hQB 0 i)
    have cS := an_continuous (hS (.inr (.inl (0, i))))
    have i1 : Integrable fun X : Config d L 1 => dT 0 i φ X * (Q * B₁) X :=
      integrable_of_continuous (cdφ.mul (cQ.mul cB))
    have i2 : Integrable fun X : Config d L 1 => B₁ X * dT 0 i Q X * φ X :=
      integrable_of_continuous ((cB.mul cdQ).mul cφ)
    have i3 : Integrable fun X : Config d L 1 => ((m.ξ (X 0)).ofLp i : ℂ) * ((Q X * Q X) * φ X) :=
      integrable_bdd_mul (memLp_xi m 0 i) ((cQ.mul cQ).mul cφ)
    have i12 : Integrable fun X : Config d L 1 =>
        dT 0 i φ X * (Q * B₁) X + 2 * (B₁ X * dT 0 i Q X * φ X) := i1.add (i2.const_mul _)
    have i4 : Integrable fun X : Config d L 1 => S (.inr (.inl (0, i))) X * (φ * Q) X :=
      integrable_of_continuous (cS.mul (cφ.mul cQ))
    have i5 : Integrable fun X : Config d L 1 => dT 0 i (Q * B₁) X * φ X :=
      integrable_of_continuous (cdQB.mul cφ)
    have k2 : ∫ X : Config d L 1, dT 0 i φ X * (Q * B₁) X = -∫ X, dT 0 i (Q * B₁) X * φ X := by
      rw [← integral_mul_dT (an_mem_test hQB) hφ 0 i]
      exact integral_congr_ae (.of_forall fun X => mul_comm _ _)
    have k3 : ∫ X : Config d L 1, ((1 / 2 : ℂ) * ((m.β (X 0) : ℂ) * dT 0 i (φ * Q * Q) X) +
        Complex.I / 2 * (((m.ξ (X 0)).ofLp i : ℂ) * (2 * (φ * Q * Q) X))) =
        (1 / 2 : ℂ) * (-(∫ X, dT 0 i (Q * B₁) X * φ X) + 2 * ∫ X, B₁ X * dT 0 i Q X * φ X) +
          Complex.I * ∫ X, ((m.ξ (X 0)).ofLp i : ℂ) * ((Q X * Q X) * φ X) := by
      rw [← k2, ← integral_const_mul, ← integral_add i1 (i2.const_mul _), ← integral_const_mul,
        ← integral_const_mul, ← integral_add (i12.const_mul (1 / 2 : ℂ)) (i3.const_mul _)]
      refine integral_congr_ae ?_
      filter_upwards [k1] with X hX
      rw [hX]
      simp only [Pi.mul_apply]; ring
    rw [k3] at h
    have i45 : Integrable fun X : Config d L 1 => S (.inr (.inl (0, i))) X * (φ * Q) X +
        (1 / 2 : ℂ) * (dT 0 i (Q * B₁) X * φ X) := i4.add (i5.const_mul _)
    have k4 : ∫ X, ((-Complex.I) • T) X * φ X = -Complex.I *
        ((∫ X, S (.inr (.inl (0, i))) X * (φ * Q) X) + (1 / 2 : ℂ) * (∫ X, dT 0 i (Q * B₁) X * φ X) -
          ∫ X, B₁ X * dT 0 i Q X * φ X) := by
      rw [← integral_const_mul, ← integral_add i4 (i5.const_mul _),
        ← integral_sub i45 i2, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun X => ?_)
      simp only [hTdef, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]; ring
    rw [k4, ← h]
    change ∫ X : Config d L 1, ((m.ξ (X 0)).ofLp i : ℂ) * ((Q X * Q X) * φ X) = _
    linear_combination (∫ X : Config d L 1, ((m.ξ (X 0)).ofLp i : ℂ) * ((Q X * Q X) * φ X)) *
      Complex.I_sq
  choose X₁ hX₁ hX₁' using hξ
  -- `ζ Q³`
  obtain ⟨Z₁, hZ₁, hZ₁'⟩ : ∃ Z₁ : Config d L 1 → ℂ, IsAnalytic Z₁ ∧
      ∀ᵐ X : Config d L 1, (m.ζ (X 0) : ℂ) * (Q * Q * Q) X = Z₁ X := by
    have hQQ := an_mul hQ hQ
    set T : Config d L 1 → ℂ := (Complex.I / 2) • (∑ i, (dT 0 i (Q * X₁ i) -
      (3 : ℂ) • (X₁ i * dT 0 i Q))) - Q * Q * S (.inr (.inr ())) with hTdef
    have hQX (i) := an_mul hQ (hX₁ i)
    have hT : IsAnalytic T := an_sub (an_const_smul (isAnalytic_sum _ fun i _ =>
      an_sub (isAnalytic_dT (hQX i) 0 i) (an_const_smul (an_mul (hX₁ i) (isAnalytic_dT hQ 0 i)) _)) _)
      (an_mul hQQ (hS _))
    refine ⟨T, hT, ae_mul_eq_of_test (memLp_zeta m 0) (an_continuous (an_mul hQQ hQ))
      (an_continuous hT) fun φ hφ => ?_⟩
    have hφQ := mul_mem_test' hφ tQ
    have hφQQ := mul_mem_test' hφQ tQ
    have h := main (.inr (.inr ())) (φ * Q * Q) hφQQ
    simp only [reduceCtorEq, ite_false, d0, Pi.zero_apply, mul_zero, sub_zero, Sum.inr.injEq,
      Finset.sum_const_zero, ite_true, zero_sub, zero_add] at h
    have cφ := continuous_of_mem_test hφ
    have cQ := an_continuous hQ
    have cX (i) := an_continuous (hX₁ i)
    have cdφ (i) := continuous_of_mem_test (dT_mem_test hφ 0 i)
    have cdQ (i) := continuous_of_mem_test (dT_mem_test tQ 0 i)
    have cdQX (i) := an_continuous (isAnalytic_dT (hQX i) 0 i)
    have cS := an_continuous (hS (.inr (.inr ())))
    have i1 (i : Fin d) : Integrable fun X : Config d L 1 => dT 0 i φ X * (Q * X₁ i) X :=
      integrable_of_continuous ((cdφ i).mul (cQ.mul (cX i)))
    have i2 (i : Fin d) : Integrable fun X : Config d L 1 => X₁ i X * dT 0 i Q X * φ X :=
      integrable_of_continuous (((cX i).mul (cdQ i)).mul cφ)
    have i3 : Integrable fun X : Config d L 1 => (m.ζ (X 0) : ℂ) * ((Q X * Q X * Q X) * φ X) :=
      integrable_bdd_mul (memLp_zeta m 0) (((cQ.mul cQ).mul cQ).mul cφ)
    have i4 : Integrable fun X : Config d L 1 => S (.inr (.inr ())) X * (φ * Q * Q) X :=
      integrable_of_continuous (cS.mul ((cφ.mul cQ).mul cQ))
    have i5 (i : Fin d) : Integrable fun X : Config d L 1 => dT 0 i (Q * X₁ i) X * φ X :=
      integrable_of_continuous ((cdQX i).mul cφ)
    have k1 : ∀ᵐ X : Config d L 1, ∀ i, ((m.ξ (X 0)).ofLp i : ℂ) * dT 0 i (φ * Q * Q * Q) X =
        dT 0 i φ X * (Q * X₁ i) X + 3 * (X₁ i X * dT 0 i Q X * φ X) := by
      filter_upwards [ae_all_iff.2 hX₁'] with X hX i
      rw [dT_mul hφQQ tQ, dT_mul hφQ tQ, dT_mul hφ tQ]
      simp only [Pi.add_apply, Pi.mul_apply, ← hX i]; ring
    have k2 (i : Fin d) : ∫ X : Config d L 1, dT 0 i φ X * (Q * X₁ i) X =
        -∫ X, dT 0 i (Q * X₁ i) X * φ X := by
      rw [← integral_mul_dT (an_mem_test (hQX i)) hφ 0 i]
      exact integral_congr_ae (.of_forall fun X => mul_comm _ _)
    have k3 : ∫ X : Config d L 1, (Complex.I / 2 * ∑ i, ((m.ξ (X 0)).ofLp i : ℂ) *
        -dT 0 i (φ * Q * Q * Q) X - (m.ζ (X 0) : ℂ) * (φ * Q * Q * Q) X) =
        (-(Complex.I / 2)) * (∑ i, (-(∫ X, dT 0 i (Q * X₁ i) X * φ X) +
          3 * ∫ X, X₁ i X * dT 0 i Q X * φ X)) -
          ∫ X, (m.ζ (X 0) : ℂ) * ((Q X * Q X * Q X) * φ X) := by
      have h3 (i : Fin d) : -(∫ X, dT 0 i (Q * X₁ i) X * φ X) +
          3 * ∫ X, X₁ i X * dT 0 i Q X * φ X = ∫ X : Config d L 1,
            (dT 0 i φ X * (Q * X₁ i) X + 3 * (X₁ i X * dT 0 i Q X * φ X)) := by
        rw [integral_add (i1 i) ((i2 i).const_mul _), k2, integral_const_mul]
      have i6 (i : Fin d) : Integrable fun X : Config d L 1 =>
          dT 0 i φ X * (Q * X₁ i) X + 3 * (X₁ i X * dT 0 i Q X * φ X) :=
        (i1 i).add ((i2 i).const_mul (3 : ℂ))
      simp only [h3]
      rw [← integral_finsetSum _ fun i _ => i6 i, ← integral_const_mul,
        ← integral_sub ((integrable_finsetSum _ fun i _ => i6 i).const_mul _) i3]
      refine integral_congr_ae ?_
      filter_upwards [k1] with X hX
      simp only [mul_neg, hX, Finset.sum_neg_distrib, Pi.mul_apply]; ring
    rw [k3] at h
    have k4 : ∫ X, T X * φ X = (Complex.I / 2) * (∑ i, ((∫ X, dT 0 i (Q * X₁ i) X * φ X) -
          3 * ∫ X, X₁ i X * dT 0 i Q X * φ X)) - ∫ X, S (.inr (.inr ())) X * (φ * Q * Q) X := by
      have h3 (i : Fin d) : (∫ X, dT 0 i (Q * X₁ i) X * φ X) - 3 * ∫ X, X₁ i X * dT 0 i Q X * φ X =
          ∫ X : Config d L 1, (dT 0 i (Q * X₁ i) X * φ X - 3 * (X₁ i X * dT 0 i Q X * φ X)) := by
        rw [integral_sub (i5 i) ((i2 i).const_mul _), integral_const_mul]
      have i6 (i : Fin d) : Integrable fun X : Config d L 1 =>
          dT 0 i (Q * X₁ i) X * φ X - 3 * (X₁ i X * dT 0 i Q X * φ X) :=
        (i5 i).sub ((i2 i).const_mul (3 : ℂ))
      simp only [h3]
      rw [← integral_finsetSum _ fun i _ => i6 i, ← integral_const_mul,
        ← integral_sub ((integrable_finsetSum _ fun i _ => i6 i).const_mul _) i4]
      refine integral_congr_ae (.of_forall fun X => ?_)
      simp only [hTdef, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul,
        sub_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring
    rw [k4, ← h]
    change ∫ X : Config d L 1, (m.ζ (X 0) : ℂ) * ((Q X * Q X * Q X) * φ X) = _
    simp only [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      mul_add, mul_sub, mul_neg, neg_mul]
    ring
  refine ⟨Q * Q * Q, Q * Q * B₁, Z₁, fun i => Q * X₁ i, an_mul (an_mul hQ hQ) hQ, fun h => ?_,
    an_mul (an_mul hQ hQ) hB₁, hZ₁, fun i => an_mul hQ (hX₁ i), ?_, hZ₁', fun i => ?_⟩
  · rcases an_eq_zero_or_of_mul (an_mul hQ hQ) hQ h with h1 | h1
    · rcases an_eq_zero_or_of_mul hQ hQ h1 with h2 | h2 <;> exact hQ0 h2
    · exact hQ0 h1
  · filter_upwards [hB₁'] with X hX
    simp only [Pi.mul_apply, ← hX]; ring
  · filter_upwards [hX₁' i] with X hX
    simp only [Pi.mul_apply] at hX ⊢
    rw [← hX]; ring

end NYMomentum.I

end
