module

public import NYMomentum.Defs.Jet
public import NYMomentum.Lib.G.LPair
public import NYMomentum.Lib.G.TestForm

/-!
# Elimination of the derivatives (tex 898-912)

From the jets of finitely many analytic functions `f_r` one obtains analytic coefficients `a_r`
(cofactors) with `∑ a_r f_r = D`, `∑ a_r ∇ f_r = 0` and `∑ a_r Δ_j f_r = 0`. The combination of the
weak equations with test functions `φ a_r` contains no derivatives of the `f_r`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- The jet as a family of functions of the configuration. -/
@[expose] noncomputable def jetT (f : Config d L n → ℂ) :
    Fin n ⊕ (Fin n × Fin d) ⊕ Unit → Config d L n → ℂ
  | .inl j => ∑ i, dT j i (dT j i f)
  | .inr (.inl (j, i)) => dT j i f
  | .inr (.inr ()) => f

omit [Fact (0 < L)] in
/-- The lift of a finite sum. -/
theorem lift_sum {κ : Type*} (s : Finset κ) (g : κ → Config d L n → ℂ) (x : Fin n → Fin d → ℝ) :
    lift (∑ k ∈ s, g k) x = ∑ k ∈ s, lift (g k) x := by
  simp only [lift, Finset.sum_apply]

omit [Fact (0 < L)] in
/-- `jetT` lifts to `jet`. -/
theorem lift_jetT (f : Config d L n → ℂ) (c : Fin n ⊕ (Fin n × Fin d) ⊕ Unit)
    (x : Fin n → Fin d → ℝ) : lift (jetT f c) x = jet f x c := by
  match c with
  | .inl j => simp only [jetT, jet, lift_sum, lift_dT]
  | .inr (.inl (j, i)) => simp only [jetT, jet, lift_dT]
  | .inr (.inr ()) => rfl

omit [Fact (0 < L)] in
/-- The jet of an analytic function is analytic. -/
theorem isAnalytic_jetT {f : Config d L n → ℂ} (hf : IsAnalytic f)
    (c : Fin n ⊕ (Fin n × Fin d) ⊕ Unit) : IsAnalytic (jetT f c) := by
  match c with
  | .inl j => exact isAnalytic_sum _ fun i _ => isAnalytic_dT (isAnalytic_dT hf j i) j i
  | .inr (.inl (j, i)) => exact isAnalytic_dT hf j i
  | .inr (.inr ()) => exact hf

omit [Fact (0 < L)] in
/-- Determinants of analytic matrices are analytic. -/
theorem isAnalytic_det {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ι → Config d L n → ℂ}
    (hN : ∀ r c, IsAnalytic (N r c)) :
    IsAnalytic fun X => (Matrix.of fun r c => N r c X).det := by
  have h : (fun X => (Matrix.of fun r c => N r c X).det) =
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) • ∏ i, N (σ i) i := by
    funext X
    rw [Matrix.det_apply']
    simp [Finset.sum_apply, Finset.prod_apply]
  rw [h]
  exact isAnalytic_sum _ fun σ _ => an_const_smul (isAnalytic_prod _ fun i _ => hN _ _) _

omit [Fact (0 < L)] in
/-- Entries of the adjugate of an analytic matrix are analytic. -/
theorem isAnalytic_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ι → ι → Config d L n → ℂ} (hN : ∀ r c, IsAnalytic (N r c)) (i j : ι) :
    IsAnalytic fun X => (Matrix.of fun r c => N r c X).adjugate i j := by
  have h : (fun X => (Matrix.of fun r c => N r c X).adjugate i j) = fun X =>
      (Matrix.of fun r c => (if r = j then fun _ => (Pi.single i 1 : ι → ℂ) c else N r c) X).det := by
    funext X
    rw [Matrix.adjugate_apply]
    congr 1
    ext r c
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr]
  rw [h]
  refine isAnalytic_det fun r c => ?_
  split_ifs
  · exact isAnalytic_const _
  · exact hN r c

omit [Fact (0 < L)] in
/-- The derivative of a finite sum. -/
theorem dT_sum {κ : Type*} (s : Finset κ) {g : κ → Config d L n → ℂ}
    (hg : ∀ k, g k ∈ Test d L n) (j : Fin n) (i : Fin d) :
    dT j i (∑ k ∈ s, g k) = ∑ k ∈ s, dT j i (g k) := by
  let G : κ → Test d L n := fun k => ⟨g k, hg k⟩
  have h1 : (∑ k ∈ s, G k).1 = ∑ k ∈ s, g k := Submodule.coe_sum ..
  have h2 : (∑ k ∈ s, dTL j i (G k)).1 = ∑ k ∈ s, dT j i (g k) := Submodule.coe_sum ..
  rw [← h1, ← h2, ← map_sum]
  rfl

omit [Fact (0 < L)] in
/-- The cofactor combination. -/
theorem exists_cofactors {f : Fin n ⊕ (Fin n × Fin d) ⊕ Unit → Config d L n → ℂ}
    (hf : ∀ r, IsAnalytic (f r)) {x : Fin n → Fin d → ℝ}
    (hx : (Matrix.of fun r c => jet (f r) x c).det ≠ 0) :
    ∃ (a : Fin n ⊕ (Fin n × Fin d) ⊕ Unit → Config d L n → ℂ) (Q : Config d L n → ℂ),
      (∀ r, IsAnalytic (a r)) ∧ IsAnalytic Q ∧ Q ≠ 0 ∧ ∑ r, a r * f r = Q ∧
      (∀ j i, ∑ r, a r * dT j i (f r) = 0) ∧
      ∀ j, ∑ r, a r * ∑ i, dT j i (dT j i (f r)) = 0 := by
  classical
  let N : Fin n ⊕ (Fin n × Fin d) ⊕ Unit → Fin n ⊕ (Fin n × Fin d) ⊕ Unit → Config d L n → ℂ :=
    fun r c => jetT (f r) c
  have hN : ∀ r c, IsAnalytic (N r c) := fun r c => isAnalytic_jetT (hf r) c
  have key : ∀ c X, ∑ r, (Matrix.of fun r c => N r c X).adjugate (.inr (.inr ())) r * N r c X =
      (Matrix.of fun r c => N r c X).det *
        (1 : Matrix (Fin n ⊕ (Fin n × Fin d) ⊕ Unit) (Fin n ⊕ (Fin n × Fin d) ⊕ Unit) ℂ)
          (.inr (.inr ())) c := fun c X => by
    have h := congrFun (congrFun (Matrix.adjugate_mul (Matrix.of fun r c => N r c X))
      (.inr (.inr ()))) c
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    exact h
  refine ⟨fun r X => (Matrix.of fun r c => N r c X).adjugate (.inr (.inr ())) r,
    fun X => (Matrix.of fun r c => N r c X).det, fun r => isAnalytic_adjugate hN _ r,
    isAnalytic_det hN, fun h => hx ?_, ?_, fun j i => ?_, fun j => ?_⟩
  · have h1 := congrFun h (D.cover d L n x)
    refine Eq.trans ?_ h1
    congr 1
    ext r c
    exact (lift_jetT (f r) c x).symm
  · funext X
    have h1 := key (.inr (.inr ())) X
    rw [Matrix.one_apply_eq, mul_one] at h1
    rw [Finset.sum_apply]
    exact h1
  · funext X
    have h1 := key (.inr (.inl (j, i))) X
    rw [Matrix.one_apply_ne (by simp), mul_zero] at h1
    rw [Finset.sum_apply]
    exact h1
  · funext X
    have h1 := key (.inl j) X
    rw [Matrix.one_apply_ne (by simp), mul_zero] at h1
    rw [Finset.sum_apply]
    exact h1

/-- The pointwise elimination identity. -/
theorem sum_biDens (W : Interaction d R) (m : Multipliers d L βs) (X : Config d L n) {κ : Type*}
    [Fintype κ] (p Q : ℂ) (Dp : Fin n → Fin d → ℂ) (a f : κ → ℂ) (Da Df : κ → Fin n → Fin d → ℂ)
    (h0 : ∑ r, a r * f r = Q) (h1 : ∀ j i, ∑ r, a r * Df r j i = 0)
    (h2 : ∀ j, ∑ i, ∑ r, Da r j i * Df r j i = 0) :
    ∑ r, biDens W m X (p * a r) (f r) (fun j i => Dp j i * a r + p * Da r j i) (Df r) =
      ∑ j, (∑ i, (-(Complex.I / 2)) * (((m.ξ (X j)).ofLp i : ℂ) *
        (Dp j i * Q + p * ∑ r, Da r j i * f r)) - (m.ζ (X j) : ℂ) * (Q * p))
      + ((∑ i, ∑ j ∈ Finset.Ioi i,
        (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) : ℝ) : ℂ) * (Q * p) := by
  have e0 : ∑ r, p * a r * f r = Q * p := by
    rw [← h0, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  have e1 : ∑ r, (1 / 2 : ℂ) * ∑ j, ∑ i, (m.β (X j) : ℂ) *
      ((Dp j i * a r + p * Da r j i) * Df r j i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    rw [Finset.sum_comm]
    have : ∀ i, ∑ r, (m.β (X j) : ℂ) * ((Dp j i * a r + p * Da r j i) * Df r j i) =
        (m.β (X j) : ℂ) * p * ∑ r, Da r j i * Df r j i := fun i => by
      have h3 : ∑ r, (m.β (X j) : ℂ) * ((Dp j i * a r + p * Da r j i) * Df r j i) =
          (m.β (X j) : ℂ) * Dp j i * (∑ r, a r * Df r j i) +
            (m.β (X j) : ℂ) * p * ∑ r, Da r j i * Df r j i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [h3, h1, mul_zero, zero_add]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, h2, mul_zero]
  have e2 : ∑ r, (Complex.I / 2) * ∑ j, ∑ i, ((m.ξ (X j)).ofLp i : ℂ) *
      (p * a r * Df r j i - (Dp j i * a r + p * Da r j i) * f r) =
      ∑ j, ∑ i, (-(Complex.I / 2)) * (((m.ξ (X j)).ofLp i : ℂ) *
        (Dp j i * Q + p * ∑ r, Da r j i * f r)) := by
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : ∑ r, ((m.ξ (X j)).ofLp i : ℂ) *
        (p * a r * Df r j i - (Dp j i * a r + p * Da r j i) * f r) =
        ((m.ξ (X j)).ofLp i : ℂ) * (p * (∑ r, a r * Df r j i) - (Dp j i * (∑ r, a r * f r) +
          p * ∑ r, Da r j i * f r)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [h3, h1, h0]
    ring
  have e3 : ∑ r, ∑ j, (m.ζ (X j) : ℂ) * (p * a r * f r) = ∑ j, (m.ζ (X j) : ℂ) * (Q * p) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, e0]
  simp only [biDens, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e1, e2, e3, ← Finset.mul_sum, e0, zero_add]

end NYMomentum.G

end
