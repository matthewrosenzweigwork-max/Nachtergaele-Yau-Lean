module

public import NYMomentum.Lib.C.FormBounds
public import NYMomentum.Lib.K.SymV
public import NYMomentum.Lib.L.Homog

/-!
# Coercivity of the local form

(e:coerc): `K_n ≥ (β_*/2) T_n + c₂ Θ - C n` in every sector, uniformly in the volume.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

public section

namespace NYMomentum.K

open C J

variable {d : ℕ} {R : ℝ}

/-- The expectation of the number of close pairs. -/
@[expose] noncomputable def pairs {L : ℝ} [Fact (0 < L)] {n : ℕ} (θ : Interaction d R)
    (ψ : L2 d L n) : ℝ := ∫ X, pairPotential θ X * ‖ψ X‖ ^ 2

section
variable {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs : ℝ}

/-- The plain pair potential is the weighted one for the constant multiplier `1`. -/
theorem measurable_pairPotential (W : Interaction d R) :
    Measurable (pairPotential W : Config d L n → ℝ) := by
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  exact (W.continuous_periodic.comp (by fun_prop :
    Continuous fun X : Config d L n => X i - X j)).measurable

/-- The plain pair potential is bounded, with a constant depending on `n`. -/
theorem exists_pairPotential_bound (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    ∃ C, ∀ X : Config d L n, |pairPotential W X| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_periodic_bound W L
  refine ⟨∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, C, fun X => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hC _)

/-- `‖ψ‖²` as an integral. -/
theorem integral_norm_sq (ψ : L2 d L n) : ∫ X, ‖ψ X‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h := @inner_self_eq_norm_sq ℂ _ _ _ _ ψ
  rw [← h, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) ψ ψ)]
  exact integral_congr_ae (ae_of_all _ fun X => (@inner_self_eq_norm_sq ℂ _ _ _ _ (ψ X)).symm)

/-- The diagonal of a multiplication operator. -/
theorem re_inner_mulOp_self {a : Config d L n → ℝ} (h : BddMeas a) (f : L2 d L n) :
    (⟪f, mulOp a f⟫_ℂ).re = ∫ X, a X * ‖f X‖ ^ 2 := by
  rw [inner_mulOp h, ← RCLike.re_eq_complex_re, ← integral_re (integrable_mulOp h f f)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  exact_mod_cast Complex.ofReal_re _

/-- The density of an `L²` function is integrable. -/
theorem integrable_norm_sq (ψ : L2 d L n) : Integrable fun X => ‖ψ X‖ ^ 2 :=
  (Lp.memLp ψ).integrable_norm_pow (by norm_num)

/-- Bounded potentials are integrable against the density. -/
theorem integrable_pairPotential (W : Interaction d R) (ψ : L2 d L n) :
    Integrable fun X => pairPotential W X * ‖ψ X‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_pairPotential_bound W L n
  exact (integrable_norm_sq ψ).bdd_mul (measurable_pairPotential W).aestronglyMeasurable
    (ae_of_all _ hC)

/-- The number of close pairs is nonnegative. -/
theorem pairs_nonneg {θ : Interaction d R} (h : ∀ X : Config d L n, 0 ≤ pairPotential θ X)
    (ψ : L2 d L n) : 0 ≤ pairs θ ψ :=
  integral_nonneg fun X => mul_nonneg (h X) (sq_nonneg _)

/-- The interaction energy is bounded by the numbers of particles and of close pairs. -/
theorem abs_integral_pairPotential_le {W θ : Interaction d R} {CΘ : ℝ}
    (h : ∀ X : Config d L n, |pairPotential W X| ≤ CΘ * (n + 2 * pairPotential θ X))
    (ψ : L2 d L n) :
    |∫ X, pairPotential W X * ‖ψ X‖ ^ 2| ≤ CΘ * (n * ‖ψ‖ ^ 2 + 2 * pairs θ ψ) := by
  have e : CΘ * (n * ‖ψ‖ ^ 2 + 2 * pairs θ ψ) =
      ∫ X, CΘ * (n * ‖ψ X‖ ^ 2 + 2 * (pairPotential θ X * ‖ψ X‖ ^ 2)) := by
    rw [integral_const_mul, integral_add ((integrable_norm_sq ψ).const_mul _)
      ((integrable_pairPotential θ ψ).const_mul _), integral_const_mul, integral_const_mul,
      integral_norm_sq, pairs]
  rw [e, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((((integrable_norm_sq ψ).const_mul _).add
    ((integrable_pairPotential θ ψ).const_mul _)).const_mul _) (ae_of_all _ fun X => ?_)
  rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_right (h X) (sq_nonneg ‖ψ X‖)
  linarith

end

/-- (e:coerc) with the sum of the squares of the momenta in place of the kinetic energy. -/
theorem exists_form_lower (hd : 1 ≤ d) (W : Interaction d R) (D : Decomposition W) {βs : ℝ}
    (hβ : 0 < βs) :
    ∃ (θ : Interaction d R) (εs c₂ CΘ : ℝ), 0 < εs ∧ 0 < c₂ ∧ 0 ≤ CΘ ∧ 0 < R ∧
      (∀ (L : ℝ) [Fact (0 < L)], 2 * R < L → ∀ (n : ℕ) (ψ : L2 d L n), 0 ≤ pairs θ ψ ∧
        |∫ X, pairPotential W X * ‖ψ X‖ ^ 2| ≤ CΘ * (n * ‖ψ‖ ^ 2 + 2 * pairs θ ψ)) ∧
      ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) [Fact (0 < L)], 2 * R < L →
        ∀ m : Multipliers d L βs, NYMomentum.L.BddBy m C₀ →
        (m.variation R < ENNReal.ofReal εs ∨ ∀ x, 0 ≤ W.toFun x) →
        ∀ (n : ℕ) (ψ : L2 d L n) (Dψ : Fin n → Fin d → L2 d L n),
          βs / 4 * ∑ j, ∑ i, ‖Dψ j i‖ ^ 2 + c₂ * pairs θ ψ - C * n * ‖ψ‖ ^ 2 ≤
            (localForm W m ψ ψ Dψ Dψ).re := by
  obtain ⟨θ, εs, c₂, CΘ, h0, hε, hc₂, hCΘ, hR, hpair, hlow⟩ := exists_symV_lower hd W D hβ
  refine ⟨θ, εs, c₂, CΘ, hε, hc₂, hCΘ, hR, fun L _ hL n ψ =>
    ⟨pairs_nonneg (fun X => (hpair L hL n X).1) ψ,
      abs_integral_pairPotential_le (fun X => (hpair L hL n X).2) ψ⟩, fun C₀ hC₀ => ?_⟩
  obtain ⟨C, hC, h⟩ := hlow C₀ hC₀
  refine ⟨C + (d * (C₀ ^ 2 / βs) + |C₀|), by positivity, fun L _ hL m hm hor n ψ Dψ => ?_⟩
  have h1 := lower_bound hβ W m hm ψ Dψ
  have h2 : c₂ * pairs θ ψ - C * n * ‖ψ‖ ^ 2 ≤ (⟪ψ, mulOp (symV W m) ψ⟫_ℂ).re := by
    rw [re_inner_mulOp_self (bddMeas_symV W m)]
    have e : c₂ * pairs θ ψ - C * n * ‖ψ‖ ^ 2 =
        ∫ X, (c₂ * (pairPotential θ X * ‖ψ X‖ ^ 2) - C * n * ‖ψ X‖ ^ 2) := by
      rw [integral_sub ((integrable_pairPotential θ ψ).const_mul _)
        ((integrable_norm_sq ψ).const_mul _), integral_const_mul, integral_const_mul,
        integral_norm_sq, pairs]
    rw [e]
    refine integral_mono_ae (((integrable_pairPotential θ ψ).const_mul _).sub
      ((integrable_norm_sq ψ).const_mul _)) ?_ ?_
    · exact (integrable_norm_sq ψ).bdd_mul (measurable_symV W m).aestronglyMeasurable
        (symV_bound m m.bdd.choose_spec W (exists_periodic_bound W L).choose_spec.2)
    · filter_upwards [h L hL m hm hor n] with X hX
      have := mul_le_mul_of_nonneg_right hX (sq_nonneg ‖ψ X‖)
      linarith
  linarith

/-- (e:coerc) in the form used in `NYMomentum.Lib.L`. -/
theorem coercive_of_form_lower {L : ℝ} [Fact (0 < L)] {βs c₂ C : ℝ} {W θ : Interaction d R}
    {m : Multipliers d L βs}
    (h : ∀ (n : ℕ) (ψ : L2 d L n) (Dψ : Fin n → Fin d → L2 d L n),
      βs / 4 * ∑ j, ∑ i, ‖Dψ j i‖ ^ 2 + c₂ * pairs θ ψ - C * n * ‖ψ‖ ^ 2 ≤
        (localForm W m ψ ψ Dψ Dψ).re) :
    NYMomentum.L.Coercive W m (βs / 2) C (fun n ψ => c₂ * pairs θ (ψ : L2 d L n)) := by
  intro n ψ Dψ hψ
  rw [NYMomentum.L.kin_eq hψ]
  have := h n ψ Dψ
  have e : ‖ψ‖ = ‖(ψ : L2 d L n)‖ := rfl
  rw [e]
  linarith

/-- **Coercivity** (e:coerc), with all constants uniform in the volume and the multipliers. -/
theorem exists_coercive (hd : 1 ≤ d) (W : Interaction d R) (D : Decomposition W) {βs : ℝ}
    (hβ : 0 < βs) :
    ∃ (θ : Interaction d R) (εs c₂ CΘ : ℝ), 0 < εs ∧ 0 < c₂ ∧ 0 ≤ CΘ ∧ 0 < R ∧
      (∀ (L : ℝ) [Fact (0 < L)], 2 * R < L → ∀ (n : ℕ) (ψ : L2 d L n), 0 ≤ pairs θ ψ ∧
        |∫ X, pairPotential W X * ‖ψ X‖ ^ 2| ≤ CΘ * (n * ‖ψ‖ ^ 2 + 2 * pairs θ ψ)) ∧
      ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) [Fact (0 < L)], 2 * R < L →
        ∀ m : Multipliers d L βs, NYMomentum.L.BddBy m C₀ →
          (m.variation R < ENNReal.ofReal εs ∨ ∀ x, 0 ≤ W.toFun x) →
          NYMomentum.L.Coercive W m (βs / 2) C (fun n ψ => c₂ * pairs θ (ψ : L2 d L n)) := by
  obtain ⟨θ, εs, c₂, CΘ, h1, h2, h3, h4, h5, h6⟩ := exists_form_lower hd W D hβ
  refine ⟨θ, εs, c₂, CΘ, h1, h2, h3, h4, fun L _ hL n ψ => h5 L hL n ψ, fun C₀ hC => ?_⟩
  obtain ⟨C₁, hC₁, h⟩ := h6 C₀ hC
  exact ⟨C₁, hC₁, fun L _ hL m hm hv =>
    coercive_of_form_lower fun n ψ Dψ => h L hL m hm hv n ψ Dψ⟩

end NYMomentum.K

end
