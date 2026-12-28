module

public import NYMomentum.Lib.M.TwoWells

/-!
# Infinite partition function for a discontinuous inverse temperature (2380-2414)

`β₀ = 1` on `{x_i < 0}` and `q²` elsewhere, with `q = p²` large. The trial state is a determinant of
`(p μ)²` packets in `Q_-` and `μ²` packets in `Q_+`; its energy is negative for every `μ`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {d : ℕ} {R : ℝ}

/-- The discontinuous multipliers: `β = 1` for `x_i < 0` and `β = q²` elsewhere. -/
@[expose] noncomputable def discM (i : Fin d) (q : ℕ) (hq : 1 ≤ q) : Multipliers d 1 1 where
  ζ := 0
  ξ := 0
  β x := if (rep x).ofLp i < 0 then 1 else (q : ℝ) ^ 2
  meas := by
    refine ⟨measurable_const, measurable_const, Measurable.ite ?_ measurable_const measurable_const⟩
    have h1 : Measurable fun x : Torus d 1 => (rep x).ofLp i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp I.measurable_rep
    exact measurableSet_lt h1 measurable_const
  bdd := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq)
    refine ⟨(q : ℝ) ^ 2, .of_forall fun x => ⟨?_, ?_, ?_⟩⟩
    · simp
    · simp
    · split_ifs
      · rwa [abs_one]
      · rw [abs_of_nonneg (by positivity)]
  lower := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq)
    refine .of_forall fun x => ?_
    split_ifs
    · exact le_rfl
    · exact h1

/-- The scaled multipliers. -/
theorem discM_scale_β (i : Fin d) (q : ℕ) (hq : 1 ≤ q) (L : ℝ) [Fact (0 < L)] (x : Torus d L) :
    ((discM i q hq).scale L).β x = if (rep x).ofLp i < 0 then 1 else (q : ℝ) ^ 2 := by
  have hL : 0 < L := Fact.out
  have h1 : rep (fun i => (((rep x).ofLp i / L : ℝ) : AddCircle (1 : ℝ))) =
      (WithLp.toLp 2 fun i => (rep x).ofLp i / L : Space d) := by
    refine I.rep_cov (L := 1) (y := WithLp.toLp 2 fun i => (rep x).ofLp i / L) fun k => ?_
    have h2 := (AddCircle.equivIco L (-(L / 2)) (x k)).2
    change (rep x).ofLp k / L ∈ _
    have h3 : (rep x).ofLp k ∈ Set.Ico (-(L / 2)) (-(L / 2) + L) := h2
    rw [Set.mem_Ico, le_div_iff₀ hL, div_lt_iff₀ hL]
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  change (if (rep (fun i => (((rep x).ofLp i / L : ℝ) : AddCircle (1 : ℝ)))).ofLp i < 0 then (1 : ℝ)
    else (q : ℝ) ^ 2) = _
  rw [h1]
  change (if (rep x).ofLp i / L < 0 then (1 : ℝ) else (q : ℝ) ^ 2) = _
  simp only [div_neg_iff, hL, hL.not_gt, and_true, and_false, false_or]

/-- Half of a symmetric double sum. -/
theorem sum_Ioi_le {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i)
    (h0 : ∀ i, 0 ≤ f i i) : ∑ i, ∑ j ∈ Finset.Ioi i, f i j ≤ 1 / 2 * ∑ i, ∑ j, f i j := by
  have h1 := Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag f
  have h2 : ∑ i, ∑ j ∈ Finset.Ioi i, (f j i + f i j) =
      2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hf j i]; ring
  have h3 : ∑ i, ∑ j ∈ {i}ᶜ, f j i ≤ ∑ i, ∑ j, f i j := by
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [hf _ i]
    rw [← Finset.sum_compl_add_sum {i} fun j => f i j, Finset.sum_singleton]
    linarith [h0 i]
  linarith

/-- The index set of the packets: a grid in `Q_-` and a grid in `Q_+`. -/
abbrev Idx (p μ : ℕ) := (Fin (p * μ) × Fin (p * μ)) ⊕ (Fin μ × Fin μ)

/-- Radii of the packets. -/
@[expose] noncomputable def rad (s : ℝ) (p μ : ℕ) : Idx p μ → ℝ :=
  Sum.elim (fun _ => s / (p * μ : ℕ)) fun _ => s / μ

/-- Centres of the packets. -/
@[expose] noncomputable def cen (L s : ℝ) (i₀ i₁ : Fin d) (z : Space d) (p μ : ℕ) :
    Idx p μ → Torus d L :=
  Sum.elim (fun a => I.cov d L (ctr s i₀ i₁ ((-1 / 2 : ℝ) • z) (p * μ) a))
    fun a => I.cov d L (ctr s i₀ i₁ ((1 / 2 : ℝ) • z) μ a)

/-- Inverse temperature at a packet. -/
@[expose] noncomputable def bet (q : ℕ) {p μ : ℕ} : Idx p μ → ℝ :=
  Sum.elim (fun _ => 1) fun _ => (q : ℝ) ^ 2

/-- The bound for the interaction between two packets. -/
@[expose] noncomputable def pairB (q : ℕ) (κ M : ℝ) {p μ : ℕ} : Idx p μ → Idx p μ → ℝ
  | .inl _, .inl _ => M
  | .inl _, .inr _ => (1 + (q : ℝ) ^ 2) / 2 * -κ
  | .inr _, .inl _ => (1 + (q : ℝ) ^ 2) / 2 * -κ
  | .inr _, .inr _ => (q : ℝ) ^ 2 * M

section

variable {W : Interaction d R} {z : Space d} {i : Fin d} {s κ M : ℝ} {L : ℝ} [Fact (0 < L)]
  {i₀ i₁ : Fin d} {p μ : ℕ}

theorem loc_inl (h : Wells W z i s κ M) (h01 : i₀ ≠ i₁) (a : Fin (p * μ) × Fin (p * μ))
    {x : Torus d L} (hx : ‖rep (x - cen L s i₀ i₁ z p μ (.inl a))‖ ≤ rad s p μ (.inl a) / 4) :
    Loc L s ((-1 / 2 : ℝ) • z) x := by
  obtain ⟨y, h1, h2, -⟩ := loc_of_near h.s_pos h01 _ a hx
  exact ⟨y, h1, h2⟩

theorem loc_inr (h : Wells W z i s κ M) (h01 : i₀ ≠ i₁) (a : Fin μ × Fin μ)
    {x : Torus d L} (hx : ‖rep (x - cen L s i₀ i₁ z p μ (.inr a))‖ ≤ rad s p μ (.inr a) / 4) :
    Loc L s ((1 / 2 : ℝ) • z) x := by
  obtain ⟨y, h1, h2, -⟩ := loc_of_near h.s_pos h01 _ a hx
  exact ⟨y, h1, h2⟩

/-- The inverse temperature near a packet. -/
theorem beta_near (h : Wells W z i s κ M) (hL : 2 * R < L) (h01 : i₀ ≠ i₁) (q : ℕ) (hq : 1 ≤ q)
    (a : Idx p μ) {x : Torus d L} (hx : ‖rep (x - cen L s i₀ i₁ z p μ a)‖ ≤ rad s p μ a / 4) :
    ((discM i q hq).scale L).β x = bet q a := by
  rw [discM_scale_β]
  rcases a with a | a
  · rw [ite_eq_left (h.sign_neg hL (loc_inl h h01 a hx))]; rfl
  · rw [ite_eq_right (not_lt.2 (h.sign_pos hL (loc_inr h h01 a hx)).le)]; rfl

/-- The interaction between two packets. -/
theorem pair_near (h : Wells W z i s κ M) (hL : 2 * R < L) (h01 : i₀ ≠ i₁) (q : ℕ)
    (a b : Idx p μ) {x y : Torus d L}
    (hx : ‖rep (x - cen L s i₀ i₁ z p μ a)‖ ≤ rad s p μ a / 4)
    (hy : ‖rep (y - cen L s i₀ i₁ z p μ b)‖ ≤ rad s p μ b / 4) :
    (bet q a + bet q b) / 2 * W.periodic L (x - y) ≤ pairB q κ M a b := by
  have hM := h.bound_periodic hL (x - y)
  rcases a with a | a <;> rcases b with b | b
  · change ((1 : ℝ) + 1) / 2 * _ ≤ M
    linarith
  · have h1 := h.attr_periodic hL (loc_inl h h01 a hx) (loc_inr h h01 b hy)
    rw [← A.periodic_neg, neg_sub] at h1
    change (1 + (q : ℝ) ^ 2) / 2 * _ ≤ (1 + (q : ℝ) ^ 2) / 2 * -κ
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · have h1 := h.attr_periodic hL (loc_inl h h01 b hy) (loc_inr h h01 a hx)
    change ((q : ℝ) ^ 2 + 1) / 2 * _ ≤ (1 + (q : ℝ) ^ 2) / 2 * -κ
    rw [add_comm]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · change ((q : ℝ) ^ 2 + (q : ℝ) ^ 2) / 2 * _ ≤ (q : ℝ) ^ 2 * M
    rw [add_self_div_two]
    exact mul_le_mul_of_nonneg_left hM (by positivity)

/-- The packets are separated. -/
theorem sep_cen (h : Wells W z i s κ M) (hL : 2 * R < L) (h01 : i₀ ≠ i₁) (a b : Idx p μ)
    (hab : a ≠ b) (x : Torus d L) (hx : ‖rep (x - cen L s i₀ i₁ z p μ a)‖ ≤ rad s p μ a / 4) :
    ¬‖rep (x - cen L s i₀ i₁ z p μ b)‖ ≤ rad s p μ b / 4 := by
  intro hy
  have key (ε : ℝ) (hε : |ε| = 1) (k : ℕ) (a b : Fin k × Fin k) (hab : a ≠ b)
      (hx : ‖rep (x - I.cov d L (ctr s i₀ i₁ ((ε / 2) • z) k a))‖ ≤ s / k / 4)
      (hy : ‖rep (x - I.cov d L (ctr s i₀ i₁ ((ε / 2) • z) k b))‖ ≤ s / k / 4) : False := by
    obtain ⟨y, h1, h2, h3⟩ := loc_of_near h.s_pos h01 _ a hx
    obtain ⟨y', h1', h2', h3'⟩ := loc_of_near h.s_pos h01 _ b hy
    have h4 : y = y' := by
      rw [← h.rep_eq hL hε h2, ← h.rep_eq hL hε h2', h1, h1']
    subst h4
    obtain ⟨j, hj⟩ := ctr_sep h.s_pos h01 ((ε / 2) • z) hab
    have h5 := abs_le.1 (h3 j)
    have h6 := abs_le.1 (h3' j)
    have hk : (0 : ℝ) < k := by exact_mod_cast a.1.pos
    have h7 : 0 < s / k := div_pos h.s_pos hk
    have h8 : |(ctr s i₀ i₁ ((ε / 2) • z) k a).ofLp j - (ctr s i₀ i₁ ((ε / 2) • z) k b).ofLp j| ≤
        s / k / 2 := abs_le.2 ⟨by linarith [h5.1, h5.2, h6.1, h6.2],
          by linarith [h5.1, h5.2, h6.1, h6.2]⟩
    linarith
  rcases a with a | a <;> rcases b with b | b
  · exact key (-1) (by norm_num) _ a b (fun h => hab (congrArg _ h)) hx hy
  · have h1 := h.sign_neg hL (loc_inl h h01 a hx)
    have h2 := h.sign_pos hL (loc_inr h h01 b hy)
    linarith
  · have h1 := h.sign_neg hL (loc_inl h h01 b hy)
    have h2 := h.sign_pos hL (loc_inr h h01 a hx)
    linarith
  · exact key 1 (by norm_num) _ a b (fun h => hab (congrArg _ h)) hx hy

end

/-- The energy bound for the trial state. -/
theorem energy_nonpos {s κ M K : ℝ} (hs : 0 < s) (hκ : 0 < κ) {p : ℕ}
    (hp : K / s ^ 2 + M ≤ κ * p ^ 2 / 2) (hp1 : 1 ≤ p) {μ : ℕ} (hμ : 1 ≤ μ) :
    1 / 2 * (K * ∑ a : Idx p μ, bet (p ^ 2) a * (rad s p μ a)⁻¹ ^ 2) +
      1 / 2 * ∑ a : Idx p μ, ∑ b : Idx p μ, pairB (p ^ 2) κ M a b ≤ 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  have hμ0 : (0 : ℝ) < μ := by exact_mod_cast hμ
  have h1 : ∑ a : Idx p μ, bet (p ^ 2) a * (rad s p μ a)⁻¹ ^ 2 =
      2 * (p : ℝ) ^ 4 * μ ^ 4 / s ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp only [bet, rad, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have h2 : ∑ a : Idx p μ, ∑ b : Idx p μ, pairB (p ^ 2) κ M a b =
      2 * (p : ℝ) ^ 4 * μ ^ 4 * M - (1 + (p : ℝ) ^ 4) * p ^ 2 * μ ^ 4 * κ := by
    simp only [Fintype.sum_sum_type, pairB, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [h1, h2]
  have h3 : 0 ≤ (p : ℝ) ^ 4 * μ ^ 4 * (κ * p ^ 2 / 2 - (K / s ^ 2 + M)) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hp)
  have h4 : 0 ≤ (p : ℝ) ^ 2 * μ ^ 4 * κ := by positivity
  have h5 : 1 / 2 * (K * (2 * (p : ℝ) ^ 4 * μ ^ 4 / s ^ 2)) = (p : ℝ) ^ 4 * μ ^ 4 * (K / s ^ 2) := by
    ring
  rw [h5]
  nlinarith

/-- **The grand-canonical partition function can be infinite** for a discontinuous inverse
temperature. -/
theorem discontinuous_beta (hd : 2 ≤ d) (W : Interaction d R) (hneg : ∃ x, W.toFun x < 0) :
    ∃ (m : Multipliers d 1 1) (i : Fin d) (q : ℕ), 2 ≤ q ∧ m.ζ = 0 ∧ m.ξ = 0 ∧
      (∀ x, m.β x = if (rep x).ofLp i < 0 then 1 else (q : ℝ) ^ 2) ∧ ∀ (L : ℝ) [Fact (0 < L)], 2 * R < L →
      ∀ B : ∀ n, sector d L n →L[ℂ] sector d L n,
        (∀ n, IsNegExp (localK W (m.scale L) n) (isSelfAdjoint_localK one_pos W _ n) (B n)) →
        ∑' n, (B n).positiveTrace = ∞ := by
  obtain ⟨z, i, s, κ, M, h⟩ := exists_wells (by omega) W hneg
  obtain ⟨p₀, hp₀⟩ := exists_nat_ge ((packK d / s ^ 2 + M) * 2 / κ)
  set p : ℕ := max p₀ 2 with hpdef
  have hp2 : 2 ≤ p := le_max_right _ _
  have hpκ : packK d / s ^ 2 + M ≤ κ * p ^ 2 / 2 := by
    have h1 : (p₀ : ℝ) ≤ p := by exact_mod_cast le_max_left _ _
    have h2 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    have h3 := (div_le_iff₀ h.κ_pos).1 hp₀
    nlinarith [h.κ_pos, mul_le_mul_of_nonneg_left h1 h.κ_pos.le,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg h.κ_pos.le (zero_le_one.trans h2))]
  have hq : 2 ≤ p ^ 2 := by nlinarith
  have hq1 : 1 ≤ p ^ 2 := by omega
  refine ⟨discM i (p ^ 2) hq1, i, p ^ 2, hq, rfl, rfl, fun x => rfl, ?_⟩
  intro L _ hL B hB
  set i₀ : Fin d := ⟨0, by omega⟩ with hi₀
  set i₁ : Fin d := ⟨1, by omega⟩ with hi₁
  have h01 : i₀ ≠ i₁ := by simp [hi₀, hi₁]
  have key (μ : ℕ) (hμ : 1 ≤ μ) : 1 ≤ (B (Fintype.card (Idx p μ))).positiveTrace := by
    set n := Fintype.card (Idx p μ) with hn
    set e : Fin n ≃ Idx p μ := (Fintype.equivFin (Idx p μ)).symm with he
    have hsL : s < 2 * L := by
      have h1 := h.range i
      have h2 := abs_nonneg (z.ofLp i)
      have h3 : 0 < L := Fact.out
      linarith
    have hrad (a : Idx p μ) : 0 < rad s p μ a ∧ rad s p μ a < 2 * L := by
      have h1 (k : ℕ) (hk : 1 ≤ k) : 0 < s / k ∧ s / k < 2 * L := by
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        exact ⟨div_pos h.s_pos (by linarith), (div_le_self h.s_pos.le hk').trans_lt hsL⟩
      rcases a with a | a
      · exact h1 _ a.1.pos
      · exact h1 _ a.1.pos
    obtain ⟨ψ, hψ, D, hD, hE⟩ := exists_packet_state W ((discM i (p ^ 2) hq1).scale L)
      (by rfl) (by rfl) (ℓ := rad s p μ ∘ e) (fun l => (hrad _).1) (fun l => (hrad _).2)
      (c := cen L s i₀ i₁ z p μ ∘ e)
      (fun a b hab x hx => sep_cen h hL h01 (e a) (e b) (e.injective.ne hab) x hx)
      (bet (p ^ 2) ∘ e) (fun a x hx => beta_near h hL h01 _ hq1 (e a) hx)
      (v := 1 / 2 * ∑ a : Idx p μ, ∑ b : Idx p μ, pairB (p ^ 2) κ M a b)
      fun σ X hX => by
        set f : Fin n → Fin n → ℝ := fun j k => pairB (p ^ 2) κ M (e (σ j)) (e (σ k)) with hf
        have h1 : C.symV W ((discM i (p ^ 2) hq1).scale L) X ≤
            ∑ j, ∑ k ∈ Finset.Ioi j, f j k := by
          rw [C.symV]
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          rw [beta_near h hL h01 _ hq1 (e (σ j)) (hX j), beta_near h hL h01 _ hq1 (e (σ k)) (hX k)]
          exact pair_near h hL h01 _ _ _ (hX j) (hX k)
        have h2 := sum_Ioi_le f (fun j k => by
          simp only [hf]
          rcases e (σ j) with a | a <;> rcases e (σ k) with b | b <;> rfl) (fun j => by
          simp only [hf]
          rcases e (σ j) with a | a
          · exact h.M_nonneg
          · exact mul_nonneg (by positivity) h.M_nonneg)
        have h3 : ∑ j, ∑ k, f j k = ∑ a : Idx p μ, ∑ b : Idx p μ, pairB (p ^ 2) κ M a b := by
          rw [← Equiv.sum_comp (σ.trans e)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Equiv.sum_comp (σ.trans e)]
          rfl
        rw [h3] at h2
        exact h1.trans h2
    have hsum : ∑ a, (bet (p ^ 2) ∘ e) a * ((rad s p μ ∘ e) a)⁻¹ ^ 2 =
        ∑ a : Idx p μ, bet (p ^ 2) a * (rad s p μ a)⁻¹ ^ 2 :=
      Equiv.sum_comp e fun a => bet (p ^ 2) a * (rad s p μ a)⁻¹ ^ 2
    rw [hsum] at hE
    have h1 := exp_le_positiveTrace one_pos W _ (hB n) hψ hD hE
    refine le_trans ?_ h1
    refine ENNReal.one_le_ofReal.2 (Real.one_le_exp (neg_nonneg.2 ?_))
    exact energy_nonpos h.s_pos h.κ_pos hpκ (by omega) hμ
  have hinj : Function.Injective fun μ : ℕ => Fintype.card (Idx p (μ + 1)) := by
    refine StrictMono.injective (strictMono_nat_of_lt_succ fun μ => ?_)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : p * (μ + 1) ≤ p * (μ + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 := Nat.mul_le_mul h1 h1
    nlinarith
  refine top_unique ?_
  calc (∞ : ℝ≥0∞) = ∑' _μ : ℕ, (1 : ℝ≥0∞) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ ∑' μ : ℕ, (B (Fintype.card (Idx p (μ + 1)))).positiveTrace :=
        tsum_le_tsum fun μ => key (μ + 1) (by omega)
    _ ≤ _ := tsum_comp_le_tsum_of_injective hinj fun n => (B n).positiveTrace

end NYMomentum.M

end
