module

public import NYMomentum.Lib.B.SectorCAR
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.IsAnnihilation

/-!
# The annihilation operator on Fock space

`annFock f` is the bounded operator assembled from the sector operators `annS n f`; it is the
unique bounded operator with the defining property `IsAnnihilation f`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The squared norms of the sector components are summable. -/
theorem summable_sq (Ψ : Fock d L) : Summable fun n => ‖Ψ n‖ ^ 2 := by
  simpa using (lp.memℓp Ψ).summable (by simp)

/-- The squared Fock space norm is the sum over the sectors. -/
theorem norm_sq_eq (Ψ : Fock d L) : ‖Ψ‖ ^ 2 = ∑' n, ‖Ψ n‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by simp) Ψ

/-- Bound for the components of `a(f) Ψ`. -/
theorem annS_sq_le (f : H1 d L) (Ψ : Fock d L) (n : ℕ) :
    ‖annS n f (Ψ (n + 1))‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖Ψ (n + 1)‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_annS_le f _) 2

/-- The components of `a(f) Ψ` are square summable. -/
theorem summable_annS (f : H1 d L) (Ψ : Fock d L) :
    Summable fun n => ‖annS n f (Ψ (n + 1))‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (annS_sq_le f Ψ)
    (((summable_nat_add_iff 1).2 (summable_sq Ψ)).mul_left _)

/-- The annihilation operator on Fock space. -/
def annFock (f : H1 d L) : Fock d L →L[ℂ] Fock d L :=
  LinearMap.mkContinuous
    { toFun := fun Ψ => ⟨fun n => annS n f (Ψ (n + 1)),
        memℓp_gen (by simpa using summable_annS f Ψ)⟩
      map_add' := fun Ψ Φ => by
        ext1; funext n
        exact map_add (annS n f) (Ψ (n + 1)) (Φ (n + 1))
      map_smul' := fun c Ψ => by
        ext1; funext n
        exact map_smul (annS n f) c (Ψ (n + 1)) }
    ‖f‖ fun Ψ => by
      refine lp.norm_le_of_tsum_le (by simp) (by positivity) ?_
      have h1 := (summable_nat_add_iff 1).2 (summable_sq Ψ)
      have h2 : ∑' n, ‖annS n f (Ψ (n + 1))‖ ^ 2 ≤ (‖f‖ * ‖Ψ‖) ^ 2 := by
        refine ((summable_annS f Ψ).tsum_le_tsum (annS_sq_le f Ψ) (h1.mul_left _)).trans ?_
        rw [tsum_mul_left, mul_pow, norm_sq_eq Ψ, (summable_sq Ψ).tsum_eq_zero_add]
        gcongr
        exact le_add_of_nonneg_left (by positivity)
      simpa using h2

/-- Components of `annFock`. -/
theorem annFock_apply (f : H1 d L) (Ψ : Fock d L) (n : ℕ) :
    annFock f Ψ n = annS n f (Ψ (n + 1)) := rfl

/-- `‖a(f)‖ ≤ ‖f‖`. -/
theorem norm_annFock_le (f : H1 d L) : ‖annFock f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- Pointwise formula for the sector operator. -/
theorem annS_ae (f : H1 d L) (Ψ : sector d L (n + 1)) :
    ((annS n f Ψ : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] fun X =>
      (Real.sqrt (n + 1) : ℂ) * ∫ x, conj (f x) * (Ψ : L2 d L (n + 1)) (Fin.cons x X) := by
  rw [coe_annS]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (n + 1) : ℂ) (contr f (Ψ : L2 d L (n + 1))),
    contr_ae f (Ψ : L2 d L (n + 1))] with X h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

/-- `annFock f` satisfies the defining formula. -/
theorem isAnnihilation_annFock (f : H1 d L) : IsAnnihilation f (annFock f) := fun Ψ n =>
  annS_ae f (Ψ (n + 1))

/-- An operator with the defining property of `a(f)` is `annFock f`. -/
theorem eq_annFock_of_isAnnihilation {f : H1 d L} {A : Fock d L →L[ℂ] Fock d L}
    (hA : IsAnnihilation f A) : A = annFock f := by
  refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => Subtype.ext (Lp.ext ?_))
  filter_upwards [hA Ψ n, isAnnihilation_annFock f Ψ n] with X h1 h2
  rw [h1, h2]

/-- Existence and uniqueness of the annihilation operator. -/
theorem existsUnique_isAnnihilation (f : H1 d L) :
    ∃! A : Fock d L →L[ℂ] Fock d L, IsAnnihilation f A :=
  ⟨annFock f, isAnnihilation_annFock f, fun _ hA => eq_annFock_of_isAnnihilation hA⟩

end NYMomentum.B

end
