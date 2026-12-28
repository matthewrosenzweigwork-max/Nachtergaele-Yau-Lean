module

public import NYMomentum.Lib.E.Commutator
public import NYMomentum.Lib.J.Pairs
public import NYMomentum.Lib.K.EigenTest
public import NYMomentum.Lib.K.Smeared

/-!
# The commutator with a weighted pair interaction

(2294-2314): `a(f)` with `∑_{i<j} ½ (b(xᵢ) + b(xⱼ)) W(xᵢ - xⱼ)`. The commutator is expressed by
`pairOp`, with the weight on the contracted or on the remaining particle.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The weighted pair interaction. -/
def uW (W : Interaction d R) (b : Torus d L → ℝ) (X : Config d L n) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, (b (X i) + b (X j)) / 2 * W.periodic L (X i - X j)

/-- The part of the weighted interaction with the particle `0`. -/
def uF (W : Interaction d R) (b : Torus d L → ℝ) (j : Fin n) (X : Config d L (n + 1)) : ℝ :=
  (b (X 0) + b (X j.succ)) / 2 * potF W j X

theorem measurable_uW (W : Interaction d R) {b : Torus d L → ℝ} (hb : BW b) :
    Measurable (uW W b : Config d L n → ℝ) := by
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  exact (((hb.1.comp (measurable_pi_apply i)).add (hb.1.comp (measurable_pi_apply j))).div_const
    2).mul (W.continuous_periodic.comp (by fun_prop :
      Continuous fun X : Config d L n => X i - X j)).measurable

theorem bddMeas_uW (W : Interaction d R) {b : Torus d L → ℝ} (hb : BW b) :
    C.BddMeas (uW W b : Config d L n → ℝ) := by
  obtain ⟨C₁, hC⟩ := hb.2
  obtain ⟨M, hM0, hM⟩ := C.exists_periodic_bound W L
  refine C.bddMeas_of_bound (measurable_uW W hb)
    (C := ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, C₁ * M) (ae_of_all _ fun X => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  have h1 : |(b (X i) + b (X j)) / 2| ≤ C₁ := by
    have hi := abs_le.1 (hC (X i)); have hj := abs_le.1 (hC (X j))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact mul_le_mul h1 (hM _) (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- The weighted interaction is symmetric. -/
theorem uW_perm (W : Interaction d R) (b : Torus d L → ℝ) (σ : Equiv.Perm (Fin n))
    (X : Config d L n) : uW W b (X ∘ σ) = uW W b X := by
  have hs : ∀ Y : Config d L n, ∀ i j, (b (Y i) + b (Y j)) / 2 * W.periodic L (Y i - Y j) =
      (b (Y j) + b (Y i)) / 2 * W.periodic L (Y j - Y i) := by
    intro Y i j
    rw [← neg_sub (Y j) (Y i), A.periodic_neg]; ring
  have h1 := J.two_mul_sum_Ioi _ (hs (X ∘ σ))
  have h2 := J.two_mul_sum_Ioi _ (hs X)
  simp only [Function.comp_apply] at h1
  rw [Equiv.sum_comp σ (fun i => ∑ j, (b (X i) + b (X (σ j))) / 2 * W.periodic L (X i - X (σ j))),
    Equiv.sum_comp σ (fun i => (b (X i) + b (X i)) / 2 * W.periodic L (X i - X i))] at h1
  have h3 : ∀ i, ∑ j, (b (X i) + b (X (σ j))) / 2 * W.periodic L (X i - X (σ j)) =
      ∑ j, (b (X i) + b (X j)) / 2 * W.periodic L (X i - X j) := fun i =>
    Equiv.sum_comp σ (fun j => (b (X i) + b (X j)) / 2 * W.periodic L (X i - X j))
  rw [Finset.sum_congr rfl fun i _ => h3 i] at h1
  have h4 : 2 * uW W b (X ∘ σ) = 2 * uW W b X := h1.trans h2.symm
  linarith

/-- Multiplication by the weighted interaction preserves the sectors. -/
theorem uW_mem (W : Interaction d R) {b : Torus d L → ℝ} (hb : BW b) {ψ : L2 d L n}
    (hψ : ψ ∈ sector d L n) : C.mulOp (uW W b) ψ ∈ sector d L n := by
  rw [B.mem_sector_iff] at hψ ⊢
  intro σ
  filter_upwards [hψ σ, C.coeFn_mulOp (bddMeas_uW W hb) ψ,
    (measurePreserving_perm (d := d) (L := L) σ).quasiMeasurePreserving.ae
      (C.coeFn_mulOp (bddMeas_uW W hb) ψ)] with X h1 h2 h3
  rw [h2, h3, h1, uW_perm]
  ring

/-- Splitting off the first particle. -/
theorem uW_succ (W : Interaction d R) (b : Torus d L → ℝ) (X : Config d L (n + 1)) :
    uW W b X = ∑ j : Fin n, uF W b j X + uW W b (X ∘ Fin.succ) := by
  rw [uW, Fin.sum_univ_succ, uW]
  congr 1
  · rw [Fin.Ioi_zero_eq_map, Finset.sum_map]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.map_succEmb_Ioi, Finset.sum_map]
    rfl

/-- `potF` with the weight on the particle `0`. -/
theorem bddMeas_uF (W : Interaction d R) {b : Torus d L → ℝ} (hb : BW b) (k : Fin (n + 1))
    (j : Fin n) : C.BddMeas fun X : Config d L (n + 1) => b (X k) * potF W j X := by
  obtain ⟨C₁, hC⟩ := hb.2
  obtain ⟨M, hM0, hM⟩ := C.exists_periodic_bound W L
  refine C.bddMeas_of_bound (C := C₁ * M) ((hb.1.comp (measurable_pi_apply k)).mul
    (W.continuous_periodic.comp (by fun_prop :
      Continuous fun X : Config d L (n + 1) => X 0 - X j.succ)).measurable) (ae_of_all _ fun X => ?_)
  rw [abs_mul]
  exact mul_le_mul (hC _) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hC (X k)))

/-- The commutator with one annihilation operator as a sum over the partners. -/
theorem inner_uW_sum (W : Interaction d R) {b : Torus d L → ℝ} (hb : BW b) (f : H1 d L)
    (Φ : L2 d L n) (Ψ : L2 d L (n + 1)) :
    ⟪ins 0 f Φ, C.mulOp (uW W b) Ψ⟫_ℂ - ⟪Φ, C.mulOp (uW W b) (contr f Ψ)⟫_ℂ =
      ∑ j : Fin n, (1 / 2 : ℂ) * (⟪ins 0 f Φ, C.mulOp (fun X => b (X 0) * potF W j X) Ψ⟫_ℂ +
        ⟪ins 0 f Φ, C.mulOp (fun X => b (X j.succ) * potF W j X) Ψ⟫_ℂ) := by
  have hs : ⟪Φ, C.mulOp (uW W b) (contr f Ψ)⟫_ℂ = ⟪ins 0 f (C.mulOp (uW W b) Φ), Ψ⟫_ℂ := by
    rw [← C.inner_mulOp_symm, contr, ContinuousLinearMap.adjoint_inner_right]
  rw [hs, L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  simp_rw [C.inner_mulOp (bddMeas_uF W hb _ _)]
  have hi := fun (k : Fin (n + 1)) (j : Fin n) =>
    C.integrable_mulOp (bddMeas_uF W hb k j) (ins 0 f Φ) Ψ
  simp_rw [← integral_add (hi 0 _) (hi (Fin.succ _) _), ← integral_const_mul]
  have hi2 : ∀ j : Fin n, Integrable fun X : Config d L (n + 1) =>
      (1 / 2 : ℂ) * (((b (X 0) * potF W j X : ℝ) : ℂ) * (conj (ins 0 f Φ X) * Ψ X) +
        ((b (X j.succ) * potF W j X : ℝ) : ℂ) * (conj (ins 0 f Φ X) * Ψ X)) := fun j =>
    ((hi 0 j).add (hi j.succ j)).const_mul (1 / 2 : ℂ)
  rw [← integral_finsetSum _ fun j _ => hi2 j]
  refine integral_congr_ae ?_
  filter_upwards [C.coeFn_mulOp (bddMeas_uW W hb) Ψ, ins_ae 0 f Φ, ins_ae 0 f (C.mulOp (uW W b) Φ),
    ae_removeNth 0 (C.coeFn_mulOp (bddMeas_uW W hb) Φ)] with X h1 h2 h3 h4
  rw [h1, h2, h3, h4, comp_succAbove_zero, RCLike.inner_apply', RCLike.inner_apply', uW_succ]
  have e : ∀ j : Fin n, (1 / 2 : ℂ) * (((b (X 0) * potF W j X : ℝ) : ℂ) *
      (conj (f (X 0) * Φ (X ∘ Fin.succ)) * Ψ X) + ((b (X j.succ) * potF W j X : ℝ) : ℂ) *
      (conj (f (X 0) * Φ (X ∘ Fin.succ)) * Ψ X)) =
      ((uF W b j X : ℝ) : ℂ) * (conj (f (X 0) * Φ (X ∘ Fin.succ)) * Ψ X) := by
    intro j
    rw [uF]; push_cast; ring
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_mul]
  simp only [map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- Weight on the contracted particle. -/
theorem inner_uF_zero (W : Interaction d R) {b : Torus d L → ℝ} (hb : BW b) (f : H1 d L)
    {Φ : L2 d L (n + 1)} (hΦ : Φ ∈ sector d L (n + 1)) {Ψ : L2 d L (n + 2)}
    (hΨ : Ψ ∈ sector d L (n + 2)) (j : Fin (n + 1)) :
    ⟪ins 0 f Φ, C.mulOp (fun X => b (X 0) * potF W j X) Ψ⟫_ℂ = -⟪Φ, pairOp W (mulH b f) Ψ⟫_ℂ := by
  rw [← inner_potF_eq W (mulH b f) hΦ hΨ j, ← mulOp_ins_zero hb, C.inner_mulOp_symm]
  congr 1
  refine Lp.ext ?_
  filter_upwards [C.coeFn_mulOp (bddMeas_uF W hb 0 j) Ψ,
    C.coeFn_mulOp hb.at0 (C.mulOp (potF W j) Ψ), C.coeFn_mulOp (bddMeas_potF W j) Ψ] with X h1 h2 h3
  rw [h1, h2, h3, K.at0]
  push_cast
  ring

/-- Weight on the other particle. -/
theorem inner_uF_succ (W : Interaction d R) {b : Torus d L → ℝ} (hb : BW b) (f : H1 d L)
    {Φ : L2 d L (n + 1)} (hΦ : Φ ∈ sector d L (n + 1)) {Ψ : L2 d L (n + 2)}
    (hΨ : Ψ ∈ sector d L (n + 2)) (j : Fin (n + 1)) :
    ⟪ins 0 f Φ, C.mulOp (fun X => b (X j.succ) * potF W j X) Ψ⟫_ℂ =
      -⟪C.mulOp (K.at0 b) Φ, pairOp W f Ψ⟫_ℂ := by
  obtain ⟨σ, hσ0, hσj⟩ := exists_perm j
  obtain ⟨τ, hτ, hsgn⟩ := perm_succAbove σ 0
  rw [hσ0] at hτ hsgn
  have e1 : A.permOp σ (ins 0 f Φ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) • ins 1 f Φ := by
    refine Lp.ext ?_
    filter_upwards [A.coeFn_permOp σ (ins 0 f Φ),
      (measurePreserving_perm (d := d) (L := L) σ).quasiMeasurePreserving.ae (ins_ae 0 f Φ),
      Lp.coeFn_smul ((Equiv.Perm.sign τ : ℤ) : ℂ) (ins 1 f Φ), ins_ae 1 f Φ,
      ae_removeNth 1 ((B.mem_sector_iff Φ).1 hΦ τ)] with X h1 h2 h3 h4 h5
    have e : (X ∘ σ) ∘ Fin.succAbove 0 = (X ∘ Fin.succAbove 1) ∘ τ := by
      funext i
      simp only [Function.comp_apply]
      rw [hτ i]
    rw [h1, h2, h3, Pi.smul_apply, h4, e, h5, smul_eq_mul, Function.comp_apply, hσ0]
    ring
  have e2 : A.permOp σ (C.mulOp (fun X => b (X j.succ) * potF W j X) Ψ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • C.mulOp (K.at0 b) (C.mulOp (potF W 0) Ψ) := by
    refine Lp.ext ?_
    filter_upwards [A.coeFn_permOp σ (C.mulOp (fun X => b (X j.succ) * potF W j X) Ψ),
      (measurePreserving_perm (d := d) (L := L) σ).quasiMeasurePreserving.ae
        (C.coeFn_mulOp (bddMeas_uF W hb j.succ j) Ψ),
      Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) (C.mulOp (K.at0 b) (C.mulOp (potF W 0) Ψ)),
      C.coeFn_mulOp hb.at0 (C.mulOp (potF W 0) Ψ), C.coeFn_mulOp (bddMeas_potF W 0) Ψ,
      (B.mem_sector_iff Ψ).1 hΨ σ] with X h1 h2 h3 h4 h5 h6
    have e : potF W j (X ∘ σ) = potF W 0 X := by
      rw [potF, potF, Function.comp_apply, Function.comp_apply, hσ0, hσj, ← A.periodic_neg,
        neg_sub]
      rfl
    rw [h1, h2, h3, Pi.smul_apply, h4, h5, h6, e, smul_eq_mul, Function.comp_apply, hσj, K.at0]
    push_cast
    ring
  have hs : conj ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = -1 := by
    have h1 := A.sign_mul_sign σ
    have h2 : ((Equiv.Perm.sign τ : ℤ) : ℂ) = -((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      simpa using hsgn
    rw [map_intCast, h2, neg_mul, h1]
  have h1 : C.mulOp (K.at0 b) (ins 1 f Φ) = ins 1 f (C.mulOp (K.at0 b) Φ) :=
    mulOp_ins_succAbove (a := b) hb.bddMeas 1 0 f Φ
  rw [← A.inner_permOp σ, e1, e2, inner_smul_left, inner_smul_right, ← mul_assoc, hs,
    ← C.inner_mulOp_symm, h1, ← inner_pairOp, neg_one_mul]

end NYMomentum.K

end
