module

public import NYMomentum.Lib.E.Forms
public import NYMomentum.Lib.K.OneBody
public import NYMomentum.Lib.K.TwoBody

/-!
# Freezing the multipliers

(2209-2262): for an eigenvector of `K_{N+2}` and every translation `y`, the integrand of the
commutator with the Hamiltonian is, up to the freezing errors, the drift `i ∑ ξᵢ(y)/β(y) ∂ᵢ`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs R : ℝ}

/-- `a(v) a(u) ψ`. -/
def A2 (u v : H1 d L) (ψ : sector d L (n + 2)) : sector d L n := annS n v (annS (n + 1) u ψ)

/-- One half of the commutator with the Hamiltonian at the translation `y`. -/
def hI (W : Interaction d R) (f₁ f₂ g₁ g₂ : CcSmooth d) (y : Torus d L)
    (ψ : sector d L (n + 2)) : ℂ :=
  ⟪A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ,
      A2 ((-(1 / 2) : ℂ) • tf L f₁.lap y) (tf L f₂.toCc y) ψ⟫_ℂ +
    ⟪A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ,
      A2 (tf L f₁.toCc y) ((-(1 / 2) : ℂ) • tf L f₂.lap y) ψ⟫_ℂ +
    ⟪A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ, commS W (tf L f₁.toCc y) (tf L f₂.toCc y) ψ⟫_ℂ

/-- One half of the derivative in the translation. -/
def hD (f₁ f₂ g₁ g₂ : CcSmooth d) (i : Fin d) (y : Torus d L) (ψ : sector d L (n + 2)) : ℂ :=
  ⟪A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ, A2 (tf L (dCc f₁ i) y) (tf L f₂.toCc y) ψ⟫_ℂ +
    ⟪A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ, A2 (tf L f₁.toCc y) (tf L (dCc f₂ i) y) ψ⟫_ℂ

/-- One half of the freezing error. -/
def hE (W : Interaction d R) (m : Multipliers d L βs) (f₁ f₂ g₁ g₂ : CcSmooth d) (y : Torus d L)
    (ψ : sector d L (n + 2)) (D : Fin (n + 2) → Fin d → L2 d L (n + 2)) : ℂ :=
  oErr m f₁ y (creS n (tf L f₂.toCc y) (A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ) : L2 d L (n + 1)) ψ D
    - oErr m f₂ y
      (creS n (tf L f₁.toCc y) (A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ) : L2 d L (n + 1)) ψ D
    + vF (fun _ => C.mulOp (uW W fun x => m.β x - m.β y)) (tf L f₁.toCc y) (tf L f₂.toCc y)
      (A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ) ψ

/-- The weighted interaction with a constant split off. -/
theorem mulOp_symV (W : Interaction d R) {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) (c : ℝ)
    (ψ : L2 d L n) : C.mulOp (C.symV W m) ψ =
      (c : ℂ) • A.mulPot W 1 ψ + C.mulOp (uW W fun x => m.β x - c) ψ := by
  refine Lp.ext ?_
  filter_upwards [C.coeFn_mulOp (C.bddMeas_symV W m) ψ,
    C.coeFn_mulOp (bddMeas_uW W (hm.bwβ.sub_const c)) ψ, A.coeFn_mulPot W 1 ψ,
    Lp.coeFn_add ((c : ℂ) • A.mulPot W 1 ψ) (C.mulOp (uW W fun x => m.β x - c) ψ),
    Lp.coeFn_smul (c : ℂ) (A.mulPot W 1 ψ)] with X h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h5, h2, Pi.smul_apply, h3, smul_eq_mul]
  have e : C.symV W m X = c * pairPotential W X + uW W (fun x => m.β x - c) X := by
    rw [C.symV, pairPotential, uW, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  push_cast
  ring

/-- Freezing `β` in the interaction. -/
theorem vF_symV (W : Interaction d R) {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) (c : ℝ)
    (f₁ f₂ : H1 d L) (χ : sector d L n) (ψ : sector d L (n + 2)) :
    vF (fun _ => C.mulOp (C.symV W m)) f₁ f₂ χ ψ =
      (c : ℂ) * ⟪χ, commS W f₁ f₂ ψ⟫_ℂ +
      vF (fun _ => C.mulOp (uW W fun x => m.β x - c)) f₁ f₂ χ ψ := by
  have h1 : ⟪(creS (n + 1) f₁ (creS n f₂ χ) : L2 d L (n + 2)),
      A.mulPot W 1 (ψ : L2 d L (n + 2))⟫_ℂ =
      ⟪χ, annS n f₂ (annS (n + 1) f₁ (potS W (n + 2) ψ))⟫_ℂ := by
    rw [← coe_potS, ← Submodule.coe_inner, inner_creS, inner_creS]
  have h2 : ⟪(χ : L2 d L n), A.mulPot W 1 (annS n f₂ (annS (n + 1) f₁ ψ) : L2 d L n)⟫_ℂ =
      ⟪χ, potS W n (annS n f₂ (annS (n + 1) f₁ ψ))⟫_ℂ := by
    rw [← coe_potS, ← Submodule.coe_inner]
  rw [vF, vF, mulOp_symV W hm c, mulOp_symV W hm c, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right, h1, h2, commS, inner_sub_right]
  ring

/-- The support conditions on a test function in a large box. -/
def InBox (L : ℝ) (f : CcSmooth d) : Prop :=
  Function.support f.toCc.1 ⊆ cube d L ∧ Function.support f.lap.1 ⊆ cube d L ∧
    ∀ i, Function.support (dCc f i).1 ⊆ cube d L

/-- One half of the frozen identity. -/
theorem half_freeze (W : Interaction d R) {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀)
    {f₁ f₂ : CcSmooth d} (g₁ g₂ : CcSmooth d) (h1 : InBox L f₁) (h2 : InBox L f₂) (y : Torus d L)
    {ψ : sector d L (n + 2)} {D : Fin (n + 2) → Fin d → L2 d L (n + 2)}
    (hψ : IsMomentum (ψ : L2 d L (n + 2)) D) :
    oF m (tf L f₁.toCc y) (tD L f₁ y) (creS n (tf L f₂.toCc y)
        (A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ) : L2 d L (n + 1)) (ψ : L2 d L (n + 2)) D -
      oF m (tf L f₂.toCc y) (tD L f₂ y) (creS n (tf L f₁.toCc y)
        (A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ) : L2 d L (n + 1)) (ψ : L2 d L (n + 2)) D +
      vF (fun _ => C.mulOp (C.symV W m)) (tf L f₁.toCc y) (tf L f₂.toCc y)
        (A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ) ψ =
    (m.β y : ℂ) * hI W f₁ f₂ g₁ g₂ y ψ -
      Complex.I * ∑ i, ((m.ξ y).ofLp i : ℂ) * hD f₁ f₂ g₁ g₂ i y ψ -
      2 * (m.ζ y : ℂ) * ⟪A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ,
        A2 (tf L f₁.toCc y) (tf L f₂.toCc y) ψ⟫_ℂ + hE W m f₁ f₂ g₁ g₂ y ψ D := by
  set G := A2 (tf L g₁.toCc y) (tf L g₂.toCc y) ψ with hG
  have e1 : ∀ u : H1 d L, ⟪vone u, hh (creS n (tf L f₂.toCc y) G : L2 d L (n + 1))
      (ψ : L2 d L (n + 2))⟫_ℂ = ⟪G, A2 u (tf L f₂.toCc y) ψ⟫_ℂ := fun u => by
    rw [inner_hh_annS, inner_creS, A2]
  have e2 : ∀ u : H1 d L, ⟪vone u, hh (creS n (tf L f₁.toCc y) G : L2 d L (n + 1))
      (ψ : L2 d L (n + 2))⟫_ℂ = -⟪G, A2 (tf L f₁.toCc y) u ψ⟫_ℂ := fun u => by
    rw [inner_hh_annS, inner_creS, A2, annS_swap, inner_neg_right]
  have hc : conj (-Complex.I) = Complex.I := by simp
  have s1 : ∀ (u v : H1 d L), A2 ((-Complex.I) • u) v ψ = Complex.I • A2 u v ψ := fun u v => by
    rw [A2, annS_smul, hc, map_smul, A2]
  have s2 : ∀ (u v : H1 d L), A2 u ((-Complex.I) • v) ψ = Complex.I • A2 u v ψ := fun u v => by
    rw [A2, annS_smul, hc, A2]
  have r1 : ∀ (u v : sector d L n), ⟪u, Complex.I • v⟫_ℂ = Complex.I * ⟪u, v⟫_ℂ :=
    fun u v => inner_smul_right u v _
  rw [oF_eq hm f₁ h1.1 h1.2.1 h1.2.2 y _ hψ, oF_eq hm f₂ h2.1 h2.2.1 h2.2.2 y _ hψ,
    vF_symV W hm (m.β y)]
  simp only [tD, e1, e2, s1, s2, r1]
  have e3 : ∑ i, ((m.ξ y).ofLp i : ℂ) * hD f₁ f₂ g₁ g₂ i y ψ =
      ∑ i, ((m.ξ y).ofLp i : ℂ) * ⟪G, A2 (tf L (dCc f₁ i) y) (tf L f₂.toCc y) ψ⟫_ℂ +
      ∑ i, ((m.ξ y).ofLp i : ℂ) * ⟪G, A2 (tf L f₁.toCc y) (tf L (dCc f₂ i) y) ψ⟫_ℂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hD, mul_add]
  have e4 : ∀ t : Fin d → ℂ, ∑ i, ((m.ξ y).ofLp i : ℂ) * (Complex.I * t i) =
      Complex.I * ∑ i, ((m.ξ y).ofLp i : ℂ) * t i := fun t => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e5 : ∀ t : Fin d → ℂ, ∑ i, ((m.ξ y).ofLp i : ℂ) * -(Complex.I * t i) =
      -(Complex.I * ∑ i, ((m.ξ y).ofLp i : ℂ) * t i) := fun t => by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e3, e4, e5, hI, hE]
  ring

/-- **The frozen identity** (2209-2262). -/
theorem freeze_identity (W : Interaction d R) {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀)
    {f₁ f₂ g₁ g₂ : CcSmooth d} (h1 : InBox L f₁) (h2 : InBox L f₂) (h3 : InBox L g₁)
    (h4 : InBox L g₂) (y : Torus d L) {ψ : sector d L (n + 2)} {E : ℝ}
    (hE' : (ψ, (E : ℂ) • ψ) ∈ localGraph W m (n + 2))
    {D : Fin (n + 2) → Fin d → L2 d L (n + 2)} (hψ : IsMomentum (ψ : L2 d L (n + 2)) D) :
    (m.β y : ℂ) * (hI W f₁ f₂ g₁ g₂ y ψ - conj (hI W g₁ g₂ f₁ f₂ y ψ)) =
      Complex.I * ∑ i, ((m.ξ y).ofLp i : ℂ) *
        (hD f₁ f₂ g₁ g₂ i y ψ + conj (hD g₁ g₂ f₁ f₂ i y ψ)) -
      (hE W m f₁ f₂ g₁ g₂ y ψ D - conj (hE W m g₁ g₂ f₁ f₂ y ψ D)) := by
  have h := eigen_identity W m (isMomentum_tf f₁ h1.1 h1.2.2 y) (isMomentum_tf f₂ h2.1 h2.2.2 y)
    (isMomentum_tf g₁ h3.1 h3.2.2 y) (isMomentum_tf g₂ h4.1 h4.2.2 y) hE' hψ
  have e1 := half_freeze W hm g₁ g₂ h1 h2 y hψ
  have e2 := congrArg conj (half_freeze W hm f₁ f₂ h3 h4 y hψ)
  have h' := (e1.symm.trans h).trans e2
  simp only [map_add, map_sub, map_mul, map_sum, Complex.conj_I, Complex.conj_ofReal,
    inner_conj_symm, Complex.conj_ofNat] at h'
  simp only [mul_add, Finset.sum_add_distrib]
  linear_combination h'

end NYMomentum.K

end
