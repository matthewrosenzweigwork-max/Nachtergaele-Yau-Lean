module

public import NYMomentum.Defs.LocalGraph
public import NYMomentum.Lib.K.OneSlot

/-!
# Testing the eigenvalue equation

(2209-2235): for an eigenvector `ψ` of `K_{N+2}` the eigenvalue equation is tested with
`a(f₁)* a(f₂)* a(g₂) a(g₁) ψ`, and the same with `f` and `g` exchanged. In the difference the
eigenvalue and the form of `K_N` cancel, and only commutators remain.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs R : ℝ}

/-- The one-body form of `f` and `hh χ ψ`. -/
def oF (m : Multipliers d L βs) (f : H1 d L) (Df : Fin 1 → Fin d → L2 d L 1) (χ : L2 d L n)
    (ψ : L2 d L (n + 1)) (D : Fin (n + 1) → Fin d → L2 d L (n + 1)) : ℂ :=
  localForm (freeInteraction d) m (vone f) (hh χ ψ) Df (fun _ i => hh χ (D 0 i))

/-- The commutator of `a(f₂) a(f₁)` with the interaction `V`, tested against `χ`. -/
def vF (V : ∀ k, L2 d L k →L[ℂ] L2 d L k) (f₁ f₂ : H1 d L) (χ : sector d L n)
    (ψ : sector d L (n + 2)) : ℂ :=
  ⟪(creS (n + 1) f₁ (creS n f₂ χ) : L2 d L (n + 2)), V (n + 2) ψ⟫_ℂ -
    ⟪(χ : L2 d L n), V n (annS n f₂ (annS (n + 1) f₁ ψ) : L2 d L n)⟫_ℂ

/-- The weak eigenvalue equation tested with `a(f₁)* a(f₂)* χ`. -/
theorem test_two (W : Interaction d R) (m : Multipliers d L βs) {f₁ f₂ : H1 d L}
    {Df₁ Df₂ : Fin 1 → Fin d → L2 d L 1} (h1 : IsMomentum (vone f₁) Df₁)
    (h2 : IsMomentum (vone f₂) Df₂) {ψ : sector d L (n + 2)}
    {D : Fin (n + 2) → Fin d → L2 d L (n + 2)} (hD : IsMomentum (ψ : L2 d L (n + 2)) D) {E : ℂ}
    (hE : ∀ (φ : sector d L (n + 2)) (Dφ : Fin (n + 2) → Fin d → L2 d L (n + 2)),
      IsMomentum (φ : L2 d L (n + 2)) Dφ →
      localForm W m (φ : L2 d L (n + 2)) (ψ : L2 d L (n + 2)) Dφ D = E * ⟪φ, ψ⟫_ℂ)
    {χ : sector d L n} {Dχ DF : Fin n → Fin d → L2 d L n} (hχ : IsMomentum (χ : L2 d L n) Dχ)
    (hF : IsMomentum (annS n f₂ (annS (n + 1) f₁ ψ) : L2 d L n) DF) :
    E * ⟪χ, annS n f₂ (annS (n + 1) f₁ ψ)⟫_ℂ =
      oF m f₁ Df₁ (creS n f₂ χ : L2 d L (n + 1)) (ψ : L2 d L (n + 2)) D -
      oF m f₂ Df₂ (creS n f₁ χ : L2 d L (n + 1)) (ψ : L2 d L (n + 2)) D +
      vF (fun _ => C.mulOp (C.symV W m)) f₁ f₂ χ ψ +
      localForm W m (χ : L2 d L n) (annS n f₂ (annS (n + 1) f₁ ψ) : L2 d L n) Dχ DF := by
  obtain ⟨D1, hD1⟩ := exists_isMomentum_creS f₂ h2 hχ
  obtain ⟨D2, hD2⟩ := exists_isMomentum_creS f₁ h1 hD1
  have ha := isMomentum_annS f₁ hD
  have e1 := hE _ _ hD2
  rw [localForm_split, free_creS m f₁ h1 hD1 hD hD2, free_creS m f₂ h2 hχ ha hD1, inner_creS,
    inner_creS] at e1
  have e2 : localForm (freeInteraction d) m (vone f₂) (hh (χ : L2 d L n)
      (annS (n + 1) f₁ ψ : L2 d L (n + 1))) Df₂ (fun _ i => hh (χ : L2 d L n)
        ((Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) • contr f₁ (D (Fin.succ 0) i))) =
      -oF m f₂ Df₂ (creS n f₁ χ : L2 d L (n + 1)) (ψ : L2 d L (n + 2)) D := by
    simp only [hh_annS_momentum f₁ χ hD]
    rw [hh_annS, ← neg_one_smul ℂ (hh _ _)]
    have e3 : (fun (_ : Fin 1) (i : Fin d) => -hh (creS n f₁ χ : L2 d L (n + 1)) (D 0 i)) =
        (-1 : ℂ) • fun _ i => hh (creS n f₁ χ : L2 d L (n + 1)) (D 0 i) := by
      funext s i
      rw [Pi.smul_apply, Pi.smul_apply, neg_one_smul]
    rw [e3, C.localForm_smul_right, oF]
    ring
  rw [e2] at e1
  have e4 := localForm_split W m (χ : L2 d L n) (annS n f₂ (annS (n + 1) f₁ ψ) : L2 d L n) Dχ DF
  rw [C.isMomentum_unique (isMomentum_annS f₂ ha) hF] at e1
  rw [e4, ← e1, vF]
  simp only [oF]
  ring

/-- **The tested eigenvalue equation** (2209-2235). -/
theorem eigen_identity (W : Interaction d R) (m : Multipliers d L βs) {f₁ f₂ g₁ g₂ : H1 d L}
    {Df₁ Df₂ Dg₁ Dg₂ : Fin 1 → Fin d → L2 d L 1} (h1 : IsMomentum (vone f₁) Df₁)
    (h2 : IsMomentum (vone f₂) Df₂) (h3 : IsMomentum (vone g₁) Dg₁)
    (h4 : IsMomentum (vone g₂) Dg₂) {ψ : sector d L (n + 2)} {E : ℝ}
    (hψ : (ψ, (E : ℂ) • ψ) ∈ localGraph W m (n + 2))
    {D : Fin (n + 2) → Fin d → L2 d L (n + 2)} (hD : IsMomentum (ψ : L2 d L (n + 2)) D) :
    (oF m f₁ Df₁ (creS n f₂ (annS n g₂ (annS (n + 1) g₁ ψ)) : L2 d L (n + 1)) ψ D -
      oF m f₂ Df₂ (creS n f₁ (annS n g₂ (annS (n + 1) g₁ ψ)) : L2 d L (n + 1)) ψ D +
      vF (fun _ => C.mulOp (C.symV W m)) f₁ f₂ (annS n g₂ (annS (n + 1) g₁ ψ)) ψ) =
    conj (oF m g₁ Dg₁ (creS n g₂ (annS n f₂ (annS (n + 1) f₁ ψ)) : L2 d L (n + 1)) ψ D -
      oF m g₂ Dg₂ (creS n g₁ (annS n f₂ (annS (n + 1) f₁ ψ)) : L2 d L (n + 1)) ψ D +
      vF (fun _ => C.mulOp (C.symV W m)) g₁ g₂ (annS n f₂ (annS (n + 1) f₁ ψ)) ψ) := by
  obtain ⟨D', hD', hE'⟩ := hψ
  obtain rfl := C.isMomentum_unique hD hD'
  have hE : ∀ (φ : sector d L (n + 2)) (Dφ : Fin (n + 2) → Fin d → L2 d L (n + 2)),
      IsMomentum (φ : L2 d L (n + 2)) Dφ →
      localForm W m (φ : L2 d L (n + 2)) (ψ : L2 d L (n + 2)) Dφ D = (E : ℂ) * ⟪φ, ψ⟫_ℂ := by
    intro φ Dφ hφ
    rw [← inner_smul_right]
    exact hE' φ Dφ hφ
  have hF := isMomentum_annS f₂ (isMomentum_annS f₁ hD)
  have hG := isMomentum_annS g₂ (isMomentum_annS g₁ hD)
  have e1 := test_two W m h1 h2 hD hE hG hF
  have e2 := congrArg conj (test_two W m h3 h4 hD hE hF hG)
  rw [map_mul, Complex.conj_ofReal, inner_conj_symm, map_add, C.localForm_conj] at e2
  linear_combination e2 - e1

end NYMomentum.K

end
