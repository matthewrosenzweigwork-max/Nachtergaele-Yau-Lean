module

public import NYMomentum.Lib.K.BFInt

/-!
# First order expansion of a product of four fields

Telescoping of a bounded form in four variables, and its application to the products of two pairs of
annihilation operators.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

/-- A form in four variables, additive and homogeneous for real scalars in each of them. -/
structure Form4 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (P : V → V → V → V → ℂ)
    (B : ℝ) : Prop where
  add₁ : ∀ a a' b c e, P (a + a') b c e = P a b c e + P a' b c e
  add₂ : ∀ a b b' c e, P a (b + b') c e = P a b c e + P a b' c e
  add₃ : ∀ a b c c' e, P a b (c + c') e = P a b c e + P a b c' e
  add₄ : ∀ a b c e e', P a b c (e + e') = P a b c e + P a b c e'
  smul₁ : ∀ (t : ℝ) a b c e, P ((t : ℂ) • a) b c e = t * P a b c e
  smul₂ : ∀ (t : ℝ) a b c e, P a ((t : ℂ) • b) c e = t * P a b c e
  smul₃ : ∀ (t : ℝ) a b c e, P a b ((t : ℂ) • c) e = t * P a b c e
  smul₄ : ∀ (t : ℝ) a b c e, P a b c ((t : ℂ) • e) = t * P a b c e
  bound : ∀ a b c e, ‖P a b c e‖ ≤ B * (‖a‖ * ‖b‖ * ‖c‖ * ‖e‖)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {P : V → V → V → V → ℂ} {B : ℝ}

theorem Form4.sub₁ (h : Form4 P B) (a a' b c e : V) : P (a - a') b c e = P a b c e - P a' b c e := by
  rw [eq_sub_iff_add_eq, ← h.add₁, sub_add_cancel]

theorem Form4.sub₂ (h : Form4 P B) (a b b' c e : V) : P a (b - b') c e = P a b c e - P a b' c e := by
  rw [eq_sub_iff_add_eq, ← h.add₂, sub_add_cancel]

theorem Form4.sub₃ (h : Form4 P B) (a b c c' e : V) : P a b (c - c') e = P a b c e - P a b c' e := by
  rw [eq_sub_iff_add_eq, ← h.add₃, sub_add_cancel]

theorem Form4.sub₄ (h : Form4 P B) (a b c e e' : V) : P a b c (e - e') = P a b c e - P a b c e' := by
  rw [eq_sub_iff_add_eq, ← h.add₄, sub_add_cancel]

/-- The bound with separate bounds of the four entries. -/
theorem Form4.bound' (h : Form4 P B) (hB : 0 ≤ B) {a b c e : V} {α β γ ε : ℝ} (ha : ‖a‖ ≤ α)
    (hb : ‖b‖ ≤ β) (hc : ‖c‖ ≤ γ) (he : ‖e‖ ≤ ε) : ‖P a b c e‖ ≤ B * (α * β * γ * ε) := by
  have hα := (norm_nonneg _).trans ha
  have hβ := (norm_nonneg _).trans hb
  have hγ := (norm_nonneg _).trans hc
  refine (h.bound a b c e).trans ?_
  gcongr

/-- **Telescoping**: the first order expansion of a form in four variables. -/
theorem Form4.expand (h : Form4 P B) (hB : 0 ≤ B) {a b c e a' b' c' e' da db dc de : V}
    {A t η : ℝ} (ht : 0 ≤ t) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) (hc : ‖c‖ ≤ A)
    (hb' : ‖b'‖ ≤ A) (hc' : ‖c'‖ ≤ A) (he' : ‖e'‖ ≤ A)
    (hda : ‖da‖ ≤ A) (hdb : ‖db‖ ≤ A) (hdc : ‖dc‖ ≤ A) (hde : ‖de‖ ≤ A)
    (ra : ‖a' - a + (t : ℂ) • da‖ ≤ η * t) (rb : ‖b' - b + (t : ℂ) • db‖ ≤ η * t)
    (rc : ‖c' - c + (t : ℂ) • dc‖ ≤ η * t) (re : ‖e' - e + (t : ℂ) • de‖ ≤ η * t) :
    ‖P a' b' c' e' - P a b c e + t * (P da b c e + P a db c e + P a b dc e + P a b c de)‖ ≤
      B * A ^ 3 * (4 * η + 6 * (A + η) * t) * t := by
  have hA : 0 ≤ A := (norm_nonneg _).trans ha
  -- the plain differences
  have dif : ∀ {x x' dx : V}, ‖dx‖ ≤ A → ‖x' - x + (t : ℂ) • dx‖ ≤ η * t →
      ‖x' - x‖ ≤ (A + η) * t := by
    intro x x' dx h1 h2
    have h3 : x' - x = (x' - x + (t : ℂ) • dx) - (t : ℂ) • dx := (add_sub_cancel_right _ _).symm
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
    nlinarith
  have db' := dif hdb rb
  have dc' := dif hdc rc
  have de' := dif hde re
  have id : P a' b' c' e' - P a b c e + t * (P da b c e + P a db c e + P a b dc e + P a b c de) =
      (P (a' - a + (t : ℂ) • da) b' c' e' + P a (b' - b + (t : ℂ) • db) c' e' +
        P a b (c' - c + (t : ℂ) • dc) e' + P a b c (e' - e + (t : ℂ) • de)) -
      t * ((P da (b' - b) c' e' + P da b (c' - c) e' + P da b c (e' - e)) +
        (P a db (c' - c) e' + P a db c (e' - e)) + P a b dc (e' - e)) := by
    simp only [h.add₁, h.add₂, h.add₃, h.add₄, h.sub₁, h.sub₂, h.sub₃, h.sub₄, h.smul₁, h.smul₂,
      h.smul₃, h.smul₄]
    ring
  rw [id]
  have n1 := h.bound' hB ra hb' hc' he'
  have n2 := h.bound' hB ha rb hc' he'
  have n3 := h.bound' hB ha hb rc he'
  have n4 := h.bound' hB ha hb hc re
  have m1 := h.bound' hB hda db' hc' he'
  have m2 := h.bound' hB hda hb dc' he'
  have m3 := h.bound' hB hda hb hc de'
  have m4 := h.bound' hB ha hdb dc' he'
  have m5 := h.bound' hB ha hdb hc de'
  have m6 := h.bound' hB ha hb hdc de'
  set r₁ := P (a' - a + (t : ℂ) • da) b' c' e'
  set r₂ := P a (b' - b + (t : ℂ) • db) c' e'
  set r₃ := P a b (c' - c + (t : ℂ) • dc) e'
  set r₄ := P a b c (e' - e + (t : ℂ) • de)
  set s₁ := P da (b' - b) c' e'
  set s₂ := P da b (c' - c) e'
  set s₃ := P da b c (e' - e)
  set s₄ := P a db (c' - c) e'
  set s₅ := P a db c (e' - e)
  set s₆ := P a b dc (e' - e)
  have h1 : ‖r₁ + r₂ + r₃ + r₄‖ ≤ ‖r₁‖ + ‖r₂‖ + ‖r₃‖ + ‖r₄‖ :=
    (norm_add_le _ _).trans (add_le_add_left norm_add₃_le _)
  have h2 : ‖(s₁ + s₂ + s₃) + (s₄ + s₅) + s₆‖ ≤
      (‖s₁‖ + ‖s₂‖ + ‖s₃‖) + (‖s₄‖ + ‖s₅‖) + ‖s₆‖ :=
    norm_add₃_le.trans (add_le_add_left (add_le_add norm_add₃_le (norm_add_le _ _)) _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  have h3 : ‖r₁ + r₂ + r₃ + r₄‖ ≤ 4 * (B * (A * A * A * (η * t))) := by
    refine h1.trans ?_
    have q1 : B * (η * t * A * A * A) = B * (A * A * A * (η * t)) := by ring
    have q2 : B * (A * (η * t) * A * A) = B * (A * A * A * (η * t)) := by ring
    have q3 : B * (A * A * (η * t) * A) = B * (A * A * A * (η * t)) := by ring
    rw [q1] at n1; rw [q2] at n2; rw [q3] at n3
    linarith
  have h4 : ‖(s₁ + s₂ + s₃) + (s₄ + s₅) + s₆‖ ≤ 6 * (B * (A * A * A * ((A + η) * t))) := by
    refine h2.trans ?_
    have q1 : B * (A * ((A + η) * t) * A * A) = B * (A * A * A * ((A + η) * t)) := by ring
    have q2 : B * (A * A * ((A + η) * t) * A) = B * (A * A * A * ((A + η) * t)) := by ring
    rw [q1] at m1; rw [q2] at m2 m4
    linarith
  calc _ ≤ 4 * (B * (A * A * A * (η * t))) + t * (6 * (B * (A * A * A * ((A + η) * t)))) :=
        add_le_add h3 (mul_le_mul_of_nonneg_left h4 ht)
    _ = _ := by ring

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The product of two pairs of annihilation operators in a vector. -/
def P4 (ψ : sector d L (n + 2)) (w₁ w₂ u₁ u₂ : H1 d L) : ℂ := ⟪A2 w₁ w₂ ψ, A2 u₁ u₂ ψ⟫_ℂ

theorem norm_A2_le (u v : H1 d L) (ψ : sector d L (n + 2)) :
    ‖A2 u v ψ‖ ≤ ‖u‖ * ‖v‖ * ‖ψ‖ := by
  refine (norm_annS_le _ _).trans ?_
  have := mul_le_mul_of_nonneg_left (norm_annS_le (n := n + 1) u ψ) (norm_nonneg v)
  linarith

theorem annS_add {n : ℕ} (f g : H1 d L) (ψ : sector d L (n + 1)) :
    annS n (f + g) ψ = annS n f ψ + annS n g ψ := by
  refine (A.sectorIncl d L n).injective ?_
  rw [map_add, A.sectorIncl_apply, A.sectorIncl_apply, A.sectorIncl_apply,
    ← annihilation_single_succ, ← annihilation_single_succ, ← annihilation_single_succ,
    E.annihilation_add]
  rfl

theorem A2_add_left (u u' v : H1 d L) (ψ : sector d L (n + 2)) :
    A2 (u + u') v ψ = A2 u v ψ + A2 u' v ψ := by
  rw [A2, annS_add, map_add, A2, A2]

theorem A2_add_right (u v v' : H1 d L) (ψ : sector d L (n + 2)) :
    A2 u (v + v') ψ = A2 u v ψ + A2 u v' ψ := by
  rw [A2, annS_add, A2, A2]

theorem A2_smul_left (t : ℝ) (u v : H1 d L) (ψ : sector d L (n + 2)) :
    A2 ((t : ℂ) • u) v ψ = (t : ℂ) • A2 u v ψ := by
  rw [A2, annS_smul, Complex.conj_ofReal, map_smul, A2]

theorem A2_smul_right (t : ℝ) (u v : H1 d L) (ψ : sector d L (n + 2)) :
    A2 u ((t : ℂ) • v) ψ = (t : ℂ) • A2 u v ψ := by
  rw [A2, annS_smul, Complex.conj_ofReal, A2]

theorem inner_smul_real_left' (t : ℝ) (u v : sector d L n) : ⟪(t : ℂ) • u, v⟫_ℂ = t * ⟪u, v⟫_ℂ :=
  (inner_smul_left u v _).trans (by rw [Complex.conj_ofReal])

theorem inner_smul_real_right' (t : ℝ) (u v : sector d L n) : ⟪u, (t : ℂ) • v⟫_ℂ = t * ⟪u, v⟫_ℂ :=
  inner_smul_right u v _

/-- The product of two pairs is a bounded form in four variables. -/
theorem form4_P4 (ψ : sector d L (n + 2)) : Form4 (P4 ψ) (‖ψ‖ ^ 2) where
  add₁ a a' b c e := by rw [P4, A2_add_left, inner_add_left, P4, P4]
  add₂ a b b' c e := by rw [P4, A2_add_right, inner_add_left, P4, P4]
  add₃ a b c c' e := by rw [P4, A2_add_left, inner_add_right, P4, P4]
  add₄ a b c e e' := by rw [P4, A2_add_right, inner_add_right, P4, P4]
  smul₁ t a b c e := by rw [P4, A2_smul_left, inner_smul_real_left', P4]
  smul₂ t a b c e := by rw [P4, A2_smul_right, inner_smul_real_left', P4]
  smul₃ t a b c e := by rw [P4, A2_smul_left, inner_smul_real_right', P4]
  smul₄ t a b c e := by rw [P4, A2_smul_right, inner_smul_real_right', P4]
  bound a b c e := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖A2 a b ψ‖ * ‖A2 c e ψ‖ ≤ (‖a‖ * ‖b‖ * ‖ψ‖) * (‖c‖ * ‖e‖ * ‖ψ‖) :=
          mul_le_mul (norm_A2_le _ _ _) (norm_A2_le _ _ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring

end NYMomentum.K

end
