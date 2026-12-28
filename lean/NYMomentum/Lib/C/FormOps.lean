module

public import NYMomentum.Defs.LocalForm
public import NYMomentum.Lib.C.MulOp
public import NYMomentum.Support.InteractionContinuousPeriodic

/-!
# The local form as a sum of inner products

Every term of `localForm` is an inner product `⟪f, mulOp a g⟫` with an essentially bounded
measurable real symbol `a`. Consequences: the form is sesquilinear and Hermitian on all of `L²`,
without any differentiability assumption.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- A property holding almost everywhere on the torus holds at every particle position for almost
every configuration. -/
theorem ae_eval {p : Torus d L → Prop} (h : ∀ᵐ x, p x) (j : Fin n) :
    ∀ᵐ X : Config d L n, p (X j) :=
  (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure (Torus d L))) j).ae h

/-- `β` at the `j`-th particle. -/
def symB (m : Multipliers d L βs) (j : Fin n) (X : Config d L n) : ℝ := m.β (X j)

/-- The `i`-th component of `ξ` at the `j`-th particle. -/
def symX (m : Multipliers d L βs) (j : Fin n) (i : Fin d) (X : Config d L n) : ℝ :=
  (m.ξ (X j)).ofLp i

/-- `ζ` at the `j`-th particle. -/
def symZ (m : Multipliers d L βs) (j : Fin n) (X : Config d L n) : ℝ := m.ζ (X j)

/-- The weighted pair interaction `∑_{i<j} U_β`. -/
def symV (W : Interaction d R) (m : Multipliers d L βs) (X : Config d L n) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j)

/-- The periodized interaction is bounded. -/
theorem exists_periodic_bound (W : Interaction d R) (L : ℝ) [Fact (0 < L)] :
    ∃ C, 0 ≤ C ∧ ∀ x : Torus d L, |W.periodic L x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image (W.continuous_periodic (L := L)).abs).bddAbove
  exact ⟨C, (abs_nonneg _).trans (hC ⟨0, trivial, rfl⟩), fun x => hC ⟨x, trivial, rfl⟩⟩

section Bounds

variable (m : Multipliers d L βs) {C : ℝ}
  (hC : ∀ᵐ x, |m.ζ x| ≤ C ∧ ‖m.ξ x‖ ≤ C ∧ |m.β x| ≤ C)
include hC

theorem symB_bound (j : Fin n) : ∀ᵐ X : Config d L n, |symB m j X| ≤ C :=
  ae_eval (hC.mono fun _ h => h.2.2) j

theorem symZ_bound (j : Fin n) : ∀ᵐ X : Config d L n, |symZ m j X| ≤ C :=
  ae_eval (hC.mono fun _ h => h.1) j

theorem symX_bound (j : Fin n) (i : Fin d) : ∀ᵐ X : Config d L n, |symX m j i X| ≤ C :=
  ae_eval (p := fun x => |(m.ξ x).ofLp i| ≤ C)
    (hC.mono fun x h => (PiLp.norm_apply_le (m.ξ x) i).trans h.2.1) j

theorem symV_bound (W : Interaction d R) {CW : ℝ} (hW : ∀ x : Torus d L, |W.periodic L x| ≤ CW) :
    ∀ᵐ X : Config d L n, |symV W m X| ≤ ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, C * CW := by
  filter_upwards [ae_all_iff.2 fun j => symB_bound (n := n) m hC j] with X hX
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  have h1 : |(m.β (X i) + m.β (X j)) / 2| ≤ C := by
    have hi := abs_le.1 (hX i); have hj := abs_le.1 (hX j)
    simp only [symB] at hi hj
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact mul_le_mul h1 (hW _) (abs_nonneg _) ((abs_nonneg _).trans h1)

end Bounds

theorem bddMeas_symB (m : Multipliers d L βs) (j : Fin n) : BddMeas (L := L) (symB m j) :=
  bddMeas_of_bound (m.meas.2.2.comp (measurable_pi_apply j)) (symB_bound m m.bdd.choose_spec j)

theorem bddMeas_symZ (m : Multipliers d L βs) (j : Fin n) : BddMeas (L := L) (symZ m j) :=
  bddMeas_of_bound (m.meas.1.comp (measurable_pi_apply j)) (symZ_bound m m.bdd.choose_spec j)

theorem bddMeas_symX (m : Multipliers d L βs) (j : Fin n) (i : Fin d) :
    BddMeas (L := L) (symX m j i) :=
  bddMeas_of_bound (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp m.meas.2.1).comp
    (measurable_pi_apply j)) (symX_bound m m.bdd.choose_spec j i)

theorem measurable_symV (W : Interaction d R) (m : Multipliers d L βs) :
    Measurable (symV (n := n) W m) := by
  have h1 (i : Fin n) : Measurable fun X : Config d L n => m.β (X i) :=
    m.meas.2.2.comp (measurable_pi_apply i)
  have h2 (i j : Fin n) : Measurable fun X : Config d L n => W.periodic L (X i - X j) :=
    (W.continuous_periodic.comp (by fun_prop : Continuous fun X : Config d L n => X i - X j)).measurable
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (((h1 i).add (h1 j)).div_const 2).mul (h2 i j)

theorem bddMeas_symV (W : Interaction d R) (m : Multipliers d L βs) :
    BddMeas (n := n) (symV W m) :=
  bddMeas_of_bound (measurable_symV W m)
    (symV_bound m m.bdd.choose_spec W (exists_periodic_bound W L).choose_spec.2)

private theorem integral_combine {A B C D : Config d L n → ℂ} (hA : Integrable A)
    (hB : Integrable B) (hC : Integrable C) (hD : Integrable D) :
    (∫ X, A X) - (∫ X, B X) - (∫ X, C X) + (∫ X, D X) = ∫ X, (A X - B X - C X + D X) := by
  have h1 : Integrable fun X => A X - B X := hA.sub hB
  have h2 : Integrable fun X => A X - B X - C X := h1.sub hC
  rw [← integral_sub hA hB, ← integral_sub h1 hC, ← integral_add h2 hD]

/-- The local form as a sum of inner products. -/
theorem localForm_eq (W : Interaction d R) (m : Multipliers d L βs) (f g : L2 d L n)
    (Df Dg : Fin n → Fin d → L2 d L n) :
    localForm W m f g Df Dg =
      (1 / 2 : ℂ) * ∑ j, ∑ i, ⟪Df j i, mulOp (symB m j) (Dg j i)⟫_ℂ
      - (1 / 2 : ℂ) * ∑ j, ∑ i, (⟪f, mulOp (symX m j i) (Dg j i)⟫_ℂ +
          ⟪Df j i, mulOp (symX m j i) g⟫_ℂ)
      - ∑ j, ⟪f, mulOp (symZ m j) g⟫_ℂ + ⟪f, mulOp (symV W m) g⟫_ℂ := by
  have iB (j : Fin n) (i : Fin d) := integrable_mulOp (bddMeas_symB m j) (Df j i) (Dg j i)
  have iX1 (j : Fin n) (i : Fin d) := integrable_mulOp (bddMeas_symX m j i) f (Dg j i)
  have iX2 (j : Fin n) (i : Fin d) := integrable_mulOp (bddMeas_symX m j i) (Df j i) g
  have iX (j : Fin n) (i : Fin d) : Integrable fun X =>
      (symX m j i X : ℂ) * (conj (f X) * Dg j i X) + (symX m j i X : ℂ) * (conj (Df j i X) * g X) :=
    (iX1 j i).add (iX2 j i)
  have iZ (j : Fin n) := integrable_mulOp (bddMeas_symZ m j) f g
  have iV := integrable_mulOp (bddMeas_symV W m) f g
  have e1 : ∑ j, ∑ i, ⟪Df j i, mulOp (symB m j) (Dg j i)⟫_ℂ =
      ∫ X, ∑ j, ∑ i, (symB m j X : ℂ) * (conj (Df j i X) * Dg j i X) := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => iB j i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun i _ => iB j i]
    exact Finset.sum_congr rfl fun i _ => inner_mulOp (bddMeas_symB m j) _ _
  have e2 : ∑ j, ∑ i, (⟪f, mulOp (symX m j i) (Dg j i)⟫_ℂ + ⟪Df j i, mulOp (symX m j i) g⟫_ℂ) =
      ∫ X, ∑ j, ∑ i, ((symX m j i X : ℂ) * (conj (f X) * Dg j i X) +
        (symX m j i X : ℂ) * (conj (Df j i X) * g X)) := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => iX j i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun i _ => iX j i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add (iX1 j i) (iX2 j i), inner_mulOp (bddMeas_symX m j i),
      inner_mulOp (bddMeas_symX m j i)]
  have e3 : ∑ j, ⟪f, mulOp (symZ m j) g⟫_ℂ =
      ∫ X, ∑ j, (symZ m j X : ℂ) * (conj (f X) * g X) := by
    rw [integral_finsetSum _ fun j _ => iZ j]
    exact Finset.sum_congr rfl fun j _ => inner_mulOp (bddMeas_symZ m j) _ _
  have j1 := (integrable_finsetSum Finset.univ fun j _ =>
    integrable_finsetSum Finset.univ fun i _ => iB j i).const_mul (1 / 2 : ℂ)
  have j2 := (integrable_finsetSum Finset.univ fun j _ =>
    integrable_finsetSum Finset.univ fun i _ => iX j i).const_mul (1 / 2 : ℂ)
  have j3 := integrable_finsetSum Finset.univ fun j _ => iZ j
  rw [e1, e2, e3, inner_mulOp (bddMeas_symV W m), ← integral_const_mul, ← integral_const_mul,
    integral_combine j1 j2 j3 iV]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [symB, symX, symZ, symV, Complex.ofReal_sum, Finset.sum_mul, mul_add]

/-- The local form is additive in the second pair. -/
theorem localForm_add_right (W : Interaction d R) (m : Multipliers d L βs) (f g g' : L2 d L n)
    (Df Dg Dg' : Fin n → Fin d → L2 d L n) :
    localForm W m f (g + g') Df (Dg + Dg') =
      localForm W m f g Df Dg + localForm W m f g' Df Dg' := by
  simp only [localForm_eq, Pi.add_apply, map_add, inner_add_right, Finset.sum_add_distrib]
  ring

/-- The local form is homogeneous in the second pair. -/
theorem localForm_smul_right (W : Interaction d R) (m : Multipliers d L βs) (c : ℂ)
    (f g : L2 d L n) (Df Dg : Fin n → Fin d → L2 d L n) :
    localForm W m f (c • g) Df (c • Dg) = c * localForm W m f g Df Dg := by
  simp only [localForm_eq, Pi.smul_apply, map_smul, inner_smul_right, ← mul_add, ← Finset.mul_sum]
  ring

/-- The local form is Hermitian. -/
theorem localForm_conj (W : Interaction d R) (m : Multipliers d L βs) (f g : L2 d L n)
    (Df Dg : Fin n → Fin d → L2 d L n) :
    conj (localForm W m f g Df Dg) = localForm W m g f Dg Df := by
  have h (a : Config d L n → ℝ) (u v : L2 d L n) :
      conj ⟪u, mulOp a v⟫_ℂ = ⟪v, mulOp a u⟫_ℂ := by
    rw [inner_conj_symm, inner_mulOp_symm]
  rw [localForm_eq, localForm_eq]
  simp only [map_add, map_sub, map_mul, map_sum, h, map_div₀, map_one, Complex.conj_ofNat]
  congr 4
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => add_comm _ _

end NYMomentum.C

end
