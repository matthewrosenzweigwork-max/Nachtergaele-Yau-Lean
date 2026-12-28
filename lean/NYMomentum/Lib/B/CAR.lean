module

public import NYMomentum.Defs.Annihilation
public import NYMomentum.Defs.Occupation
public import NYMomentum.Lib.B.FockAnnihilation
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Canonical anticommutation relations on Fock space

The operator `annihilation f`, its adjoint (the creation operator), the CAR, the bound
`‖a(f)‖ ≤ ‖f‖`, and the action of `occupation L k` on the sectors.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public section

namespace NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The annihilation operator has its defining property. -/
theorem isAnnihilation_annihilation (f : H1 d L) : IsAnnihilation f (annihilation f) :=
  (existsUnique_annihilation f).choose_spec.1

/-- The annihilation operator is the constructed one. -/
theorem annihilation_eq (f : H1 d L) : annihilation f = annFock f :=
  eq_annFock_of_isAnnihilation (isAnnihilation_annihilation f)

/-- Sector components of `a(f) Ψ`. -/
theorem annihilation_apply (f : H1 d L) (Ψ : Fock d L) (n : ℕ) :
    annihilation f Ψ n = annS n f (Ψ (n + 1)) := by
  rw [annihilation_eq, annFock_apply]

/-- `‖a(f)‖ ≤ ‖f‖`. -/
theorem norm_annihilation_le (f : H1 d L) : ‖annihilation f‖ ≤ ‖f‖ := by
  rw [annihilation_eq]; exact norm_annFock_le f

/-- `a(f)` annihilates the vacuum sector. -/
theorem annihilation_single_zero (f : H1 d L) (φ : sector d L 0) :
    annihilation f (lp.single 2 0 φ : Fock d L) = 0 := by
  refine lp.ext (funext fun n => ?_)
  rw [annihilation_apply, lp.single_apply_ne _ _ _ (Nat.succ_ne_zero n), map_zero]
  rfl

/-- `a(f)` maps the `(n+1)`-sector to the `n`-sector. -/
theorem annihilation_single_succ (f : H1 d L) (φ : sector d L (n + 1)) :
    annihilation f (lp.single 2 (n + 1) φ : Fock d L) = lp.single 2 n (annS n f φ) := by
  refine lp.ext (funext fun m => ?_)
  rw [annihilation_apply]
  by_cases h : m = n
  · subst h
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ (by simpa using h), map_zero]

/-- Pairing with a vector of one sector. -/
theorem inner_single (χ : sector d L n) (Φ : Fock d L) :
    ⟪(lp.single 2 n χ : Fock d L), Φ⟫_ℂ = ⟪χ, Φ n⟫_ℂ :=
  lp.inner_single_left (𝕜 := ℂ) (G := fun n : ℕ => sector d L n) n χ Φ

/-- The creation operator has no vacuum component. -/
theorem creation_zero (f : H1 d L) (Ψ : Fock d L) : (annihilation f).adjoint Ψ 0 = 0 := by
  refine ext_inner_left ℂ fun χ => ?_
  rw [← inner_single, ContinuousLinearMap.adjoint_inner_right, annihilation_single_zero,
    inner_zero_left, inner_zero_right]

/-- Creation operator formula: the `(n+1)`-component of `a(f)* Ψ` is the alternating insertion of
`f` into `Ψ n`. -/
theorem creation_succ (f : H1 d L) (Ψ : Fock d L) (n : ℕ) :
    (annihilation f).adjoint Ψ (n + 1) = creS n f (Ψ n) := by
  refine ext_inner_left ℂ fun χ => ?_
  rw [← inner_single, ContinuousLinearMap.adjoint_inner_right, annihilation_single_succ,
    inner_single, ← inner_conj_symm, ← inner_creS, inner_conj_symm]

/-- Pointwise creation operator formula. -/
theorem creation_ae (f : H1 d L) (Ψ : Fock d L) (n : ℕ) :
    (((annihilation f).adjoint Ψ (n + 1) : L2 d L (n + 1)) : Config d L (n + 1) → ℂ) =ᵐ[volume]
      fun X => (Real.sqrt (n + 1) : ℂ)⁻¹ * ∑ j : Fin (n + 1),
        (-1 : ℂ) ^ (j : ℕ) * (f (X j) * (Ψ n : L2 d L n) (X ∘ j.succAbove)) := by
  rw [creation_succ, coe_creS]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (n + 1) : ℂ)⁻¹ (alt f (Ψ n : L2 d L n)),
    alt_ae f (Ψ n : L2 d L n)] with X h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

/-- `{a(g), a(f)*} = ⟪g, f⟫`. -/
theorem car (f g : H1 d L) :
    annihilation g ∘L (annihilation f).adjoint + (annihilation f).adjoint ∘L annihilation g =
      ⟪g, f⟫_ℂ • ContinuousLinearMap.id ℂ (Fock d L) := by
  refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => ?_)
  change annihilation g ((annihilation f).adjoint Ψ) n +
    (annihilation f).adjoint (annihilation g Ψ) n = ⟪g, f⟫_ℂ • Ψ n
  rw [annihilation_apply, creation_succ]
  cases n with
  | zero => rw [creation_zero, add_zero, annS_creS_zero]
  | succ n => rw [creation_succ, annihilation_apply, annS_creS]

/-- `{a(g), a(f)} = 0`. -/
theorem car_ann (f g : H1 d L) :
    annihilation g ∘L annihilation f + annihilation f ∘L annihilation g = 0 := by
  refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => ?_)
  change annihilation g (annihilation f Ψ) n + annihilation f (annihilation g Ψ) n = 0
  rw [annihilation_apply, annihilation_apply, annihilation_apply, annihilation_apply, annS_annS]

/-- The normalized plane wave as a vector of the one-particle space. -/
noncomputable abbrev pw (L : ℝ) [Fact (0 < L)] (k : Mode d) : H1 d L := (memLp_planeWave1 (L := L) k).toLp

/-- `n_p` vanishes on the vacuum sector. -/
theorem occupation_apply_zero (k : Mode d) (Ψ : Fock d L) : occupation L k Ψ 0 = 0 :=
  creation_zero (pw L k) _

/-- `n_p` acts sector by sector. -/
theorem occupation_apply_succ (k : Mode d) (Ψ : Fock d L) (n : ℕ) :
    occupation L k Ψ (n + 1) = creS n (pw L k) (annS n (pw L k) (Ψ (n + 1))) := by
  change (annihilation (pw L k)).adjoint (annihilation (pw L k) Ψ) (n + 1) = _
  rw [creation_succ, annihilation_apply]

/-- `n_p ≥ 0`. -/
theorem occupation_isPositive (k : Mode d) : (occupation L k).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self _

/-- The component of `n_p Ψ` in a sector depends only on that component of `Ψ`. -/
theorem occupation_congr (k : Mode d) {Ψ Φ : Fock d L} (h : Ψ n = Φ n) :
    occupation L k Ψ n = occupation L k Φ n := by
  cases n with
  | zero => rw [occupation_apply_zero, occupation_apply_zero]
  | succ n => rw [occupation_apply_succ, occupation_apply_succ, h]

/-- `n_p` preserves the sectors. -/
theorem occupation_single (k : Mode d) (φ : sector d L n) :
    occupation L k (lp.single 2 n φ : Fock d L) =
      lp.single 2 n (occupation L k (lp.single 2 n φ : Fock d L) n) := by
  refine lp.ext (funext fun m => ?_)
  by_cases h : m = n
  · subst h
    rw [lp.single_apply_self]
  · have h0 : (lp.single 2 n φ : Fock d L) m = (0 : Fock d L) m := by
      rw [lp.single_apply_ne _ _ _ h]; rfl
    rw [lp.single_apply_ne _ _ _ h, occupation_congr k h0, map_zero]
    rfl

end NYMomentum.B

end
