module

public import NYMomentum.Lib.H.TailCont
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-!
# Uncountably many times with a small tail along a subsequence

(tex 1325-1344) Two applications of the Baire category theorem.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.H

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- A dense `G_δ` of the line is uncountable. -/
theorem not_countable_of_dense_isGδ {G : Set ℝ} (h1 : IsGδ G) (h2 : Dense G) : ¬ G.Countable := by
  intro h
  have h3 : Dense (G ∩ Gᶜ) := h2.inter_of_Gδ h1 h.isGδ_compl (h.dense_compl ℝ)
  rw [Set.inter_compl_self] at h3
  exact Set.not_nonempty_empty h3.nonempty

/-- Frequently small tails along the integers make the lower limit vanish. -/
theorem liminf_eq_zero_of_frequently {f : ℝ → ℝ≥0∞}
    (h : ∃ᶠ m : ℕ in atTop, f m < ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2))) (b : ℝ) :
    liminf (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * f M) atTop = 0 := by
  have h1 : Tendsto (fun m : ℕ => ENNReal.ofReal (Real.exp (b * m)) *
      ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => b * x + -x ^ 2) atTop atBot := by
      have h3 : Tendsto (fun x : ℝ => x * (b - x)) atTop atBot :=
        tendsto_id.atTop_mul_atBot₀ (tendsto_atBot_add_const_left _ b tendsto_neg_atTop_atBot |>.congr
          fun x => by simp [sub_eq_add_neg])
      exact h3.congr fun x => by ring
    have h4 := ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_atBot.comp h2).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [ENNReal.ofReal_zero] at h4
    refine h4.congr fun m => ?_
    simp only [Function.comp_apply]
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine le_antisymm (le_of_forall_pos_le_add fun e he => ?_) (by simp)
  rw [zero_add]
  refine liminf_le_of_frequently_le' ?_
  have h5 : ∃ᶠ m : ℕ in atTop, ENNReal.ofReal (Real.exp (b * m)) * f m ≤ e := by
    refine (h.and_eventually ((tendsto_order.1 h1).2 e he)).mono fun m hm => ?_
    exact le_trans (by gcongr; exact hm.1.le) hm.2.le
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).frequently h5

theorem sparse_uncountable (hd : 1 ≤ d) (W : Interaction d R) :
    ∃ (ψ : sector d L n) (Γ : DensityMatrix d L), ‖ψ‖ = 1 ∧ IsPure Γ n ψ ∧
      (∃ G : Set ℝ, IsGδ G ∧ Dense G ∧ (∀ q : ℚ, (q : ℝ) ∈ G) ∧
        (∀ t, t ∈ G ↔ ∃ᶠ m : ℕ in atTop,
          (Γ.evolve W t).tail m < ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2))) ∧
        ∀ t ∈ G, ∀ b > 0, liminf (fun M : ℝ =>
        ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop = 0) ∧
      ¬ {t : ℝ | ∀ b > 0, liminf (fun M : ℝ =>
        ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop = 0}.Countable := by
  choose T hT using fun m : ℕ => exists_tailOp d L n m
  set S := Metric.sphere (0 : sector d L n) 1
  have hSc : CompleteSpace S := Metric.isClosed_sphere.completeSpace_coe
  obtain ⟨f₀, hf₀, -⟩ := exists_unit_isTrig hd L n
  have hSn : Nonempty S := ⟨⟨f₀, by simpa [S] using hf₀⟩⟩
  -- the real-valued tail of the evolved wave function
  let F (m : ℕ) (φ : sector d L n) : ℝ := (L ^ d)⁻¹ * ‖T m (φ : L2 d L n)‖ ^ 2
  have hF (m : ℕ) : Continuous (F m) := by
    exact continuous_const.mul (((T m).continuous.comp continuous_subtypeVal).norm.pow 2)
  have hF0 {φ : sector d L n} (h1 : ‖φ‖ = 1) (h : IsTrig φ) : ∃ M₀ : ℝ, ∀ m : ℕ, M₀ ≤ m → F m φ = 0 := by
    obtain ⟨M₀, h2⟩ := h.highMass_eq_zero
    obtain ⟨Γ, hΓ⟩ := exists_isPure φ h1
    refine ⟨M₀, fun m hm => ?_⟩
    have h3 := (tail_of_isPure hΓ m).2
    rw [h2 m hm, mul_zero, mul_zero, hT m Γ φ hΓ, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h3
    exact le_antisymm h3 (mul_nonneg (inv_nonneg.2 (pow_nonneg (Fact.out : 0 < L).le _)) (by positivity))
  let O (p : ℚ × ℕ) : Set S := {ψ | ∃ m : ℕ, p.2 ≤ m ∧
    F m (sectorPropagator W n p.1 ψ) < Real.exp (-(m : ℝ) ^ 2)}
  have hO (p : ℚ × ℕ) : IsOpen (O p) := by
    have e : O p = ⋃ m : ℕ, ⋃ _ : p.2 ≤ m, {ψ : S |
        F m (sectorPropagator W n p.1 ψ) < Real.exp (-(m : ℝ) ^ 2)} := by
      ext ψ; simp [O]
    rw [e]
    refine isOpen_iUnion fun m => isOpen_iUnion fun _ => isOpen_lt ?_ continuous_const
    exact (hF m).comp ((sectorPropagator W n p.1).continuous.comp continuous_subtypeVal)
  have hOd (p : ℚ × ℕ) : Dense (O p) := by
    refine Metric.dense_iff.2 fun ψ e he => ?_
    have h1 : ‖sectorPropagator W n p.1 (ψ : sector d L n)‖ = 1 := by
      rw [norm_sectorPropagator]; simp [S]
    obtain ⟨f, h2, h3, h4⟩ := exists_isTrig_near h1 he
    obtain ⟨M₀, h5⟩ := hF0 h2 h3
    refine ⟨⟨sectorPropagator W n (-p.1) f,
      mem_sphere_zero_iff_norm.2 ((norm_sectorPropagator W _ f).trans h2)⟩, ?_, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq]
      have h6 : (ψ : sector d L n) =
          sectorPropagator W n (-p.1) (sectorPropagator W n p.1 (ψ : sector d L n)) := by
        rw [← sectorPropagator_add, neg_add_cancel, sectorPropagator_zero]
      rw [h6, dist_eq_norm, ← map_sub, norm_sectorPropagator, ← dist_eq_norm]
      exact h4
    · obtain ⟨m, hm⟩ := exists_nat_ge M₀
      refine ⟨max p.2 m, le_max_left _ _, ?_⟩
      change F _ (sectorPropagator W n p.1 (sectorPropagator W n (-p.1) f)) < _
      rw [← sectorPropagator_add, add_neg_cancel, sectorPropagator_zero,
        h5 _ (hm.trans (by exact_mod_cast le_max_right _ _))]
      exact Real.exp_pos _
  obtain ⟨ψ, hψ⟩ := (dense_iInter_of_isOpen hO hOd).nonempty
  have hψ1 : ‖(ψ : sector d L n)‖ = 1 := by simp [S]
  obtain ⟨Γ, hΓ⟩ := exists_isPure (ψ : sector d L n) hψ1
  have htail (t : ℝ) (m : ℕ) : (Γ.evolve W t).tail m < ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2)) ↔
      F m (sectorPropagator W n t ψ) < Real.exp (-(m : ℝ) ^ 2) := by
    rw [hT m _ _ (isPure_evolve hΓ W t), ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
  let G : Set ℝ := {t | ∃ᶠ m : ℕ in atTop,
    (Γ.evolve W t).tail m < ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2))}
  have hQ (q : ℚ) : (q : ℝ) ∈ G := by
    refine frequently_atTop.2 fun k => ?_
    obtain ⟨m, h1, h2⟩ := Set.mem_iInter.1 hψ (q, k)
    exact ⟨m, h1, (htail _ _).2 h2⟩
  have hGδ : IsGδ G := by
    have e : G = ⋂ k : ℕ, ⋃ m : ℕ, ⋃ _ : k ≤ m, {t : ℝ |
        F m (sectorPropagator W n t ψ) < Real.exp (-(m : ℝ) ^ 2)} := by
      ext t
      simp only [G, Set.mem_ofPred_eq, frequently_atTop, htail, Set.mem_iInter, Set.mem_iUnion,
        exists_prop]
    rw [e]
    refine IsGδ.iInter_of_isOpen fun k => isOpen_iUnion fun m => isOpen_iUnion fun _ =>
      isOpen_lt ?_ continuous_const
    exact (hF m).comp (continuous_sectorPropagator W _)
  have hGd : Dense G := (Rat.denseRange_cast (𝕜 := ℝ)).mono (by rintro _ ⟨q, rfl⟩; exact hQ q)
  have hlim : ∀ t ∈ G, ∀ b > 0, liminf (fun M : ℝ =>
      ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop = 0 :=
    fun t ht b _ => liminf_eq_zero_of_frequently ht b
  exact ⟨ψ, Γ, hψ1, hΓ, ⟨G, hGδ, hGd, hQ, fun _ => Iff.rfl, hlim⟩,
    fun h => not_countable_of_dense_isGδ hGδ hGd (h.mono fun t ht => hlim t ht)⟩

end NYMomentum.H

end
