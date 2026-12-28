module

public import NYMomentum.Lib.K.PairWeight

/-!
# Bound of the two-body freezing error

(2294-2314): the commutator of `a(f₂) a(f₁)` with a pair interaction carrying a small weight `b` is
bounded by the weighted number of particles, with constants independent of the particle number.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The commutator of one annihilation operator with the weighted interaction. -/
def c1 (W : Interaction d R) (b : Torus d L → ℝ) (f : H1 d L) (Φ : sector d L n)
    (Ψ : sector d L (n + 1)) : ℂ :=
  ⟪(creS n f Φ : L2 d L (n + 1)), C.mulOp (uW W b) (Ψ : L2 d L (n + 1))⟫_ℂ -
    ⟪(Φ : L2 d L n), C.mulOp (uW W b) (annS n f Ψ : L2 d L n)⟫_ℂ

/-- The commutator with one annihilation operator as a sum over the partners. -/
theorem c1_eq_sum (W : Interaction d R) {b : Torus d L → ℝ} (hb : BW b) (f : H1 d L)
    (Φ : sector d L n) (Ψ : sector d L (n + 1)) :
    c1 W b f Φ Ψ = (Real.sqrt (n + 1) : ℂ) *
      ∑ j : Fin n, (1 / 2 : ℂ) * (⟪ins 0 f (Φ : L2 d L n),
          C.mulOp (fun X => b (X 0) * potF W j X) (Ψ : L2 d L (n + 1))⟫_ℂ +
        ⟪ins 0 f (Φ : L2 d L n),
          C.mulOp (fun X => b (X j.succ) * potF W j X) (Ψ : L2 d L (n + 1))⟫_ℂ) := by
  have h1 : ⟪(creS n f Φ : L2 d L (n + 1)), C.mulOp (uW W b) (Ψ : L2 d L (n + 1))⟫_ℂ =
      (Real.sqrt (n + 1) : ℂ) *
        ⟪ins 0 f (Φ : L2 d L n), C.mulOp (uW W b) (Ψ : L2 d L (n + 1))⟫_ℂ := by
    rw [coe_creS, inner_smul_left, inner_alt f _ (uW_mem W hb Ψ.2), ← sqrt_mul n, map_inv₀,
      Complex.conj_ofReal, contr, ContinuousLinearMap.adjoint_inner_right]
    field_simp [sqrt_ne n]
  rw [← inner_uW_sum W hb, c1, h1, coe_annS, map_smul, inner_smul_right, mul_sub]

/-- The commutator with one annihilation operator in terms of `pairOp`. -/
theorem c1_succ (W : Interaction d R) {b : Torus d L → ℝ} (hb : BW b) (f : H1 d L)
    (Φ : sector d L (n + 1)) (Ψ : sector d L (n + 2)) :
    c1 W b f Φ Ψ = -(1 / 2 : ℂ) * (((n : ℂ) + 1) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) *
        ⟪(Φ : L2 d L (n + 1)), pairOp W (mulH b f) (Ψ : L2 d L (n + 2))⟫_ℂ +
      ((n : ℂ) + 1) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) *
        ⟪C.mulOp (K.at0 b) (Φ : L2 d L (n + 1)), pairOp W f (Ψ : L2 d L (n + 2))⟫_ℂ) := by
  rw [c1_eq_sum W hb, Finset.sum_congr rfl fun j _ => by
    rw [inner_uF_zero W hb f Φ.2 Ψ.2 j, inner_uF_succ W hb f Φ.2 Ψ.2 j]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The cut-off form of the commutator. -/
def uS (W : Interaction d R) (b : Torus d L → ℝ) (f : H1 d L) (S : Finset (Mode d))
    (Φ Ψ : Fock d L) : ℂ :=
  -(1 / 2 : ℂ) * ((∫ z, (((1 : ℝ) : ℂ)) * ⟪annihilation (dl S z) Φ,
      annihilation (wz W z (mulH b f)) (annihilation (dl S z) Ψ)⟫_ℂ) +
    ∫ z, (b z : ℂ) * ⟪annihilation (dl S z) Φ,
      annihilation (wz W z f) (annihilation (dl S z) Ψ)⟫_ℂ)

omit [Fact (0 < L)] in
theorem BW.one : BW (fun _ : Torus d L => (1 : ℝ)) := ⟨measurable_const, 1, fun _ => by simp⟩

/-- The weight `1` is the identity. -/
theorem mulOp_at0_one (ψ : L2 d L (n + 1)) : C.mulOp (K.at0 fun _ => (1 : ℝ)) ψ = ψ := by
  refine Lp.ext ?_
  filter_upwards [C.coeFn_mulOp (BW.one.at0 (n := n)) ψ] with X h
  rw [h, K.at0, Complex.ofReal_one, one_mul]

/-- **The commutator as a limit of cut-off integrals.** -/
theorem tendsto_uS (W : Interaction d R) {b : Torus d L → ℝ} (hb : BW b) (f : H1 d L)
    (Φ : sector d L n) (Ψ : sector d L (n + 1)) :
    Tendsto (fun S : Finset (Mode d) => uS W b f S (lp.single 2 n Φ) (lp.single 2 (n + 1) Ψ)) atTop
      (𝓝 (c1 W b f Φ Ψ)) := by
  cases n with
  | zero =>
    rw [c1_eq_sum W hb, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    refine tendsto_const_nhds.congr fun S => ?_
    simp [uS, annihilation_single_zero]
  | succ n =>
    rw [c1_succ W hb]
    have e : ∀ {b' : Torus d L → ℝ} (_ : BW b') (g : H1 d L) (S : Finset (Mode d)),
        ∫ z, (b' z : ℂ) * ⟪annihilation (dl S z) (lp.single 2 (n + 1) Φ : Fock d L),
          annihilation (wz W z g) (annihilation (dl S z) (lp.single 2 (n + 2) Ψ))⟫_ℂ =
        ((n : ℂ) + 1) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) *
          ⟪C.mulOp (K.at0 b') (cutP S (Φ : L2 d L (n + 1))),
            pairOp W g (cutP S (Ψ : L2 d L (n + 2)))⟫_ℂ := by
      intro b' hb' g S
      rw [← integral_third_dl_weight W hb' S g Φ Ψ]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      rw [annihilation_single_succ, annihilation_single_succ, annihilation_single_succ, inner_single,
        lp.single_apply_self]
    have h1 : ∀ {b' : Torus d L → ℝ} (_ : BW b') (g : H1 d L),
        Tendsto (fun S : Finset (Mode d) => ⟪C.mulOp (K.at0 b') (cutP S (Φ : L2 d L (n + 1))),
          pairOp W g (cutP S (Ψ : L2 d L (n + 2)))⟫_ℂ) atTop
          (𝓝 ⟪C.mulOp (K.at0 b') (Φ : L2 d L (n + 1)), pairOp W g (Ψ : L2 d L (n + 2))⟫_ℂ) := by
      intro b' _ g
      exact (((C.mulOp (K.at0 b')).continuous.tendsto _).comp (tendsto_cutP _)).inner
        (((pairOp W g).continuous.tendsto _).comp (tendsto_cutP _))
    have h2 := ((h1 BW.one (mulH b f)).const_mul
      (((n : ℂ) + 1) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ))).add ((h1 hb f).const_mul
      (((n : ℂ) + 1) * (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ)))
    have h3 := h2.const_mul (-(1 / 2 : ℂ))
    rw [mulOp_at0_one] at h3
    refine h3.congr fun S => ?_
    rw [uS, e BW.one, e hb]

/-- Bound of the cut-off form. -/
theorem norm_uS_le (W : Interaction d R) {b w : Torus d L → ℝ} (hw : BW w) (f : H1 d L)
    (h1 : ∀ z, ‖wz W z (mulH b f)‖ ≤ w z) (h2 : ∀ z, |b z| * ‖wz W z f‖ ≤ w z)
    (S : Finset (Mode d)) (Φ Ψ : Fock d L) :
    ‖uS W b f S Φ Ψ‖ ≤ nS S w Φ + nS S w Ψ := by
  have e1 := norm_third_le W (b := fun _ => (1 : ℝ)) hw (mulH b f)
    (fun z => by rw [abs_one, one_mul]; exact h1 z) S Φ Ψ
  have e2 := norm_third_le W hw f h2 S Φ Ψ
  rw [uS, norm_mul]
  have e3 : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by simp
  rw [e3]
  have e4 := norm_add_le (∫ z, (((1 : ℝ) : ℂ)) * ⟪annihilation (dl S z) Φ,
      annihilation (wz W z (mulH b f)) (annihilation (dl S z) Ψ)⟫_ℂ)
    (∫ z, (b z : ℂ) * ⟪annihilation (dl S z) Φ,
      annihilation (wz W z f) (annihilation (dl S z) Ψ)⟫_ℂ)
  linarith

/-- The commutator with two annihilation operators, one after the other. -/
theorem vF_uW (W : Interaction d R) (b : Torus d L → ℝ) (f₁ f₂ : H1 d L) (χ : sector d L n)
    (ψ : sector d L (n + 2)) :
    vF (fun _ => C.mulOp (uW W b)) f₁ f₂ χ ψ =
      c1 W b f₁ (creS n f₂ χ) ψ + c1 W b f₂ χ (annS (n + 1) f₁ ψ) := by
  rw [vF, c1, c1]
  ring

/-- **The two-body freezing error** (2294-2314), with constants independent of the number of
particles. -/
theorem norm_vF_le (W : Interaction d R) {b w : Torus d L → ℝ} (hb : BW b) (hw : BW w)
    (h0 : ∀ x, 0 ≤ w x) {f₁ f₂ g₁ g₂ : H1 d L} {A : ℝ}
    (hf1 : ‖f₁‖ ≤ A) (hf2 : ‖f₂‖ ≤ A) (hg1 : ‖g₁‖ ≤ A) (hg2 : ‖g₂‖ ≤ A)
    (h1 : ∀ z, ‖wz W z (mulH b f₁)‖ ≤ w z) (h2 : ∀ z, |b z| * ‖wz W z f₁‖ ≤ w z)
    (h3 : ∀ z, ‖wz W z (mulH b f₂)‖ ≤ w z) (h4 : ∀ z, |b z| * ‖wz W z f₂‖ ≤ w z)
    (ψ : sector d L (n + 2)) :
    ‖vF (fun _ => C.mulOp (uW W b)) f₁ f₂ (annS n g₂ (annS (n + 1) g₁ ψ)) ψ‖ ≤
      2 * A ^ 4 * (∫ z, w z * ‖f₂ z‖ ^ 2) * ‖ψ‖ ^ 2 +
        (2 * A ^ 6 + A ^ 4 + A ^ 2 + 1) * nw w (ψ : L2 d L (n + 2)) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hf1
  set Ψ : Fock d L := lp.single 2 (n + 2) ψ with hΨ
  have eG : (lp.single 2 n (annS n g₂ (annS (n + 1) g₁ ψ)) : Fock d L) =
      annihilation g₂ (annihilation g₁ Ψ) := by
    rw [hΨ, annihilation_single_succ, annihilation_single_succ]
  have eC : (lp.single 2 (n + 1) (creS n f₂ (annS n g₂ (annS (n + 1) g₁ ψ))) : Fock d L) =
      (annihilation f₂).adjoint (annihilation g₂ (annihilation g₁ Ψ)) := by
    rw [← eG]
    refine ext_inner_right ℂ fun Θ => ?_
    rw [inner_single, inner_creS, ContinuousLinearMap.adjoint_inner_left, inner_single,
      annihilation_apply]
  have eF : (lp.single 2 (n + 1) (annS (n + 1) f₁ ψ) : Fock d L) = annihilation f₁ Ψ := by
    rw [hΨ, annihilation_single_succ]
  have t1 := tendsto_uS W hb f₁ (creS n f₂ (annS n g₂ (annS (n + 1) g₁ ψ))) ψ
  have t2 := tendsto_uS W hb f₂ (annS n g₂ (annS (n + 1) g₁ ψ)) (annS (n + 1) f₁ ψ)
  have t3 := (t1.add t2).norm
  rw [← vF_uW] at t3
  have t4 := (((tendsto_pS hw f₂).const_mul (2 * A ^ 4)).mul_const (‖ψ‖ ^ 2)).add
    ((tendsto_nS hw ψ).const_mul (2 * A ^ 6 + A ^ 4 + A ^ 2 + 1))
  refine le_of_tendsto_of_tendsto' t3 t4 fun S => ?_
  rw [eC, eG, eF]
  have k1 := norm_uS_le W hw f₁ h1 h2 S
    ((annihilation f₂).adjoint (annihilation g₂ (annihilation g₁ Ψ))) Ψ
  have k2 := norm_uS_le W hw f₂ h3 h4 S (annihilation g₂ (annihilation g₁ Ψ)) (annihilation f₁ Ψ)
  have nn : ∀ Θ : Fock d L, 0 ≤ nS S w Θ := fun Θ =>
    integral_nonneg fun z => mul_nonneg (h0 z) (sq_nonneg _)
  have np : 0 ≤ pS S w f₂ := integral_nonneg fun z => mul_nonneg (h0 z) (sq_nonneg _)
  have sq : ∀ {x : ℝ}, 0 ≤ x → x ≤ A → x ^ 2 ≤ A ^ 2 := fun hx h => pow_le_pow_left₀ hx h 2
  have k3 := nS_ann_le hw h0 S g₁ Ψ
  have k4 := nS_ann_le hw h0 S g₂ (annihilation g₁ Ψ)
  have k5 := nS_ann_le hw h0 S f₁ Ψ
  have k6 := nS_cre_le hw h0 S f₂ (annihilation g₂ (annihilation g₁ Ψ))
  have m3 : nS S w (annihilation g₁ Ψ) ≤ A ^ 2 * nS S w Ψ :=
    k3.trans (mul_le_mul_of_nonneg_right (sq (norm_nonneg _) hg1) (nn _))
  have m4 : nS S w (annihilation g₂ (annihilation g₁ Ψ)) ≤ A ^ 4 * nS S w Ψ := by
    refine (k4.trans (mul_le_mul (sq (norm_nonneg _) hg2) m3 (nn _) (by positivity))).trans_eq ?_
    ring
  have m5 : nS S w (annihilation f₁ Ψ) ≤ A ^ 2 * nS S w Ψ :=
    k5.trans (mul_le_mul_of_nonneg_right (sq (norm_nonneg _) hf1) (nn _))
  have hn : ‖annihilation g₂ (annihilation g₁ Ψ)‖ ≤ A ^ 2 * ‖ψ‖ := by
    have e1 : ‖annihilation g₁ Ψ‖ ≤ A * ‖ψ‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hΨ, norm_single]
      exact mul_le_mul_of_nonneg_right ((norm_annihilation_le _).trans hg1) (norm_nonneg _)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul ((norm_annihilation_le _).trans hg2) e1 (norm_nonneg _) hA).trans_eq ?_
    ring
  have m6 : nS S w ((annihilation f₂).adjoint (annihilation g₂ (annihilation g₁ Ψ))) ≤
      2 * pS S w f₂ * (A ^ 2 * ‖ψ‖) ^ 2 + 2 * A ^ 2 * (A ^ 4 * nS S w Ψ) := by
    refine k6.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (sq (norm_nonneg _) hf2) zero_le_two) m4 (nn _)
        (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
  have e : 2 * pS S w f₂ * (A ^ 2 * ‖ψ‖) ^ 2 + 2 * A ^ 2 * (A ^ 4 * nS S w Ψ) + nS S w Ψ +
      (A ^ 4 * nS S w Ψ + A ^ 2 * nS S w Ψ) = 2 * A ^ 4 * pS S w f₂ * ‖ψ‖ ^ 2 +
        (2 * A ^ 6 + A ^ 4 + A ^ 2 + 1) * nS S w Ψ := by ring
  rw [← e]
  exact add_le_add (add_le_add m6 le_rfl) (add_le_add m4 m5)

end NYMomentum.K

end
