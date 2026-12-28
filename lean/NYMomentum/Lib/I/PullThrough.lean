module

public import NYMomentum.Lib.I.Slot
public import NYMomentum.Lib.I.OneParticle
public import NYMomentum.Defs.FreeInteraction
public import NYMomentum.Defs.LocalGraph

/-!
# The free local operators and creation operators

For `W = 0` the form of `K_{n+1}` on an insertion splits into the form of `K_1` in the inserted slot
and the form of `K_n` in the others. If `K_1 f = λ f`, then
`K_{n+1} a(f)* ψ = a(f)* (K_n ψ + λ ψ)`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs : ℝ}

theorem periodic_free (x : Torus d L) : (freeInteraction d).periodic L x = 0 := by
  simp [Interaction.periodic, freeInteraction]

/-- The free interaction term vanishes. -/
theorem inner_symV_free (m : Multipliers d L βs) (f g : L2 d L n) :
    ⟪f, C.mulOp (C.symV (freeInteraction d) m) g⟫_ℂ = 0 := by
  rw [C.inner_mulOp (C.bddMeas_symV _ m)]
  refine (integral_congr_ae (.of_forall fun X => ?_)).trans (integral_zero _ _)
  have : C.symV (freeInteraction d) m X = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [periodic_free, mul_zero]
  simp only [this, Complex.ofReal_zero, zero_mul]

/-- **Splitting of the free form** on an insertion. -/
theorem localForm_insD (m : Multipliers d L βs) (j : Fin (n + 1)) (φ : L2 d L (n + 1))
    (Dφ : Fin (n + 1) → Fin d → L2 d L (n + 1)) (f : L2 d L 1) (Df : Fin 1 → Fin d → L2 d L 1)
    (ψ : L2 d L n) (Dψ : Fin n → Fin d → L2 d L n) :
    localForm (freeInteraction d) m φ (ins j (oneV f) ψ) Dφ (insD j f Df ψ Dψ) =
      localForm (freeInteraction d) m ((insF j ψ).adjoint φ) f
        (fun _ i => (insF j ψ).adjoint (Dφ j i)) Df +
      localForm (freeInteraction d) m ((ins j (oneV f)).adjoint φ) ψ
        (fun s i => (ins j (oneV f)).adjoint (Dφ (j.succAbove s) i)) Dψ := by
  have hB : ∀ (k : ℕ) (j : Fin k), C.BddMeas (d := d) (L := L) fun X => m.β (X j) :=
    fun _ j => C.bddMeas_symB m j
  have hZ : ∀ (k : ℕ) (j : Fin k), C.BddMeas (d := d) (L := L) fun X => m.ζ (X j) :=
    fun _ j => C.bddMeas_symZ m j
  have hX (i : Fin d) : ∀ (k : ℕ) (j : Fin k),
      C.BddMeas (d := d) (L := L) fun X => (m.ξ (X j)).ofLp i := fun _ j => C.bddMeas_symX m j i
  have eB0 (g : L2 d L 1) : C.mulOp (C.symB m j) (insF j ψ g) = insF j ψ (C.mulOp (C.symB m 0) g) :=
    mulOp_insF_same (a := m.β) hB j ψ g
  have eZ0 (g : L2 d L 1) : C.mulOp (C.symZ m j) (insF j ψ g) = insF j ψ (C.mulOp (C.symZ m 0) g) :=
    mulOp_insF_same (a := m.ζ) hZ j ψ g
  have eX0 (i : Fin d) (g : L2 d L 1) :
      C.mulOp (C.symX m j i) (insF j ψ g) = insF j ψ (C.mulOp (C.symX m 0 i) g) :=
    mulOp_insF_same (a := fun x => (m.ξ x).ofLp i) (hX i) j ψ g
  have eB (s : Fin n) (χ : L2 d L n) : C.mulOp (C.symB m (j.succAbove s)) (ins j (oneV f) χ) =
      ins j (oneV f) (C.mulOp (C.symB m s) χ) := mulOp_ins_succAbove (a := m.β) hB j s _ χ
  have eZ (s : Fin n) (χ : L2 d L n) : C.mulOp (C.symZ m (j.succAbove s)) (ins j (oneV f) χ) =
      ins j (oneV f) (C.mulOp (C.symZ m s) χ) := mulOp_ins_succAbove (a := m.ζ) hZ j s _ χ
  have eX (i : Fin d) (s : Fin n) (χ : L2 d L n) :
      C.mulOp (C.symX m (j.succAbove s) i) (ins j (oneV f) χ) =
      ins j (oneV f) (C.mulOp (C.symX m s i) χ) := mulOp_ins_succAbove (a := fun x => (m.ξ x).ofLp i) (hX i) j s _ χ
  have e0 : ins j (oneV f) ψ = insF j ψ f := rfl
  rw [C.localForm_eq, C.localForm_eq, C.localForm_eq, inner_symV_free, inner_symV_free,
    inner_symV_free]
  simp only [add_zero, Fin.sum_univ_succAbove _ j, insD_same, insD_succAbove,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, eB, eZ, eX,
    ContinuousLinearMap.adjoint_inner_left]
  simp only [e0, eB0, eZ0, eX0]
  ring

/-- Pairs satisfying the weak equation of `K_n` against antisymmetric functions, without requiring
antisymmetry of the pair itself. -/
def weakGraph (m : Multipliers d L βs) (n : ℕ) : Submodule ℂ (L2 d L n × L2 d L n) where
  carrier := {u | ∃ D, IsMomentum u.1 D ∧ ∀ φ ∈ sector d L n, ∀ Dφ, IsMomentum φ Dφ →
    localForm (freeInteraction d) m φ u.1 Dφ D = ⟪φ, u.2⟫_ℂ}
  add_mem' := by
    rintro u v ⟨Du, hu, h⟩ ⟨Dv, hv, h'⟩
    refine ⟨Du + Dv, C.isMomentum_add hu hv, fun φ hm Dφ hφ => ?_⟩
    exact (C.localForm_add_right _ m _ _ _ _ _ _).trans
      (by rw [h φ hm Dφ hφ, h' φ hm Dφ hφ, Prod.snd_add, inner_add_right])
  zero_mem' := by
    refine ⟨0, C.isMomentum_zero, fun φ _ Dφ _ => ?_⟩
    have h := C.localForm_smul_right (freeInteraction d) m 0 φ 0 Dφ 0
    rw [zero_smul, zero_smul, zero_mul] at h
    exact h.trans (inner_zero_right _).symm
  smul_mem' := by
    rintro c u ⟨Du, hu, h⟩
    refine ⟨c • Du, C.isMomentum_smul c hu, fun φ hm Dφ hφ => ?_⟩
    exact (C.localForm_smul_right _ m c _ _ _ _).trans
      (by rw [h φ hm Dφ hφ, Prod.smul_snd, inner_smul_right])

theorem mem_localGraph_iff (m : Multipliers d L βs) (u v : sector d L n) :
    (u, v) ∈ localGraph (freeInteraction d) m n ↔ ((u : L2 d L n), (v : L2 d L n)) ∈ weakGraph m n := by
  constructor
  · rintro ⟨D, hD, h⟩
    exact ⟨D, hD, fun φ hm Dφ hφ => h ⟨φ, hm⟩ Dφ hφ⟩
  · rintro ⟨D, hD, h⟩
    exact ⟨D, hD, fun φ Dφ hφ => h φ φ.2 Dφ hφ⟩

/-- The contraction of an antisymmetric function in any slot is antisymmetric. -/
theorem adjoint_ins_mem (j : Fin (n + 1)) (g : B.H1 d L) {φ : L2 d L (n + 1)}
    (hφ : φ ∈ sector d L (n + 1)) : (ins j g).adjoint φ ∈ sector d L n := by
  have h : (ins j g).adjoint φ = (-1 : ℂ) ^ (j : ℕ) • contr g φ := by
    refine ext_inner_left ℂ fun χ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_ins_left j g χ hφ, inner_smul_right]
  rw [h]
  exact Submodule.smul_mem _ _ (contr_mem g hφ)

/-- One insertion satisfies the weak equation. -/
theorem ins_mem_weakGraph (m : Multipliers d L βs) (j : Fin (n + 1)) {f : L2 d L 1} {lam : ℂ}
    (hf : (f, lam • f) ∈ weakGraph m 1) {ψ χ : L2 d L n} (hψ : (ψ, χ) ∈ weakGraph m n) :
    (ins j (oneV f) ψ, ins j (oneV f) (χ + lam • ψ)) ∈ weakGraph m (n + 1) := by
  obtain ⟨Df, hDf, h1⟩ := hf
  obtain ⟨Dψ, hDψ, h2⟩ := hψ
  refine ⟨insD j f Df ψ Dψ, isMomentum_insD j hDf hDψ, fun φ hφ Dφ hDφ => ?_⟩
  refine (localForm_insD m j φ Dφ f Df ψ Dψ).trans ?_
  rw [h1 _ (mem_sector_one _) _ (isMomentum_adjoint_insF j ψ hDφ),
    h2 _ (adjoint_ins_mem j _ hφ) _ (isMomentum_adjoint_ins j _ hDφ)]
  simp only [ContinuousLinearMap.adjoint_inner_left, map_add, map_smul, inner_add_right,
    inner_smul_right, insF_apply]
  ring

/-- **Pull-through formula**: `K_{n+1} a(f)* ψ = a(f)* (K_n ψ + λ ψ)` if `K_1 f = λ f`. -/
theorem creS_mem_localGraph (m : Multipliers d L βs) {f : sector d L 1} {lam : ℂ}
    (hf : (f, lam • f) ∈ localGraph (freeInteraction d) m 1) {ψ χ : sector d L n}
    (hψ : (ψ, χ) ∈ localGraph (freeInteraction d) m n) :
    (creS n (oneV (f : L2 d L 1)) ψ, creS n (oneV (f : L2 d L 1)) (χ + lam • ψ)) ∈
      localGraph (freeInteraction d) m (n + 1) := by
  rw [mem_localGraph_iff] at hf hψ ⊢
  have h : ∑ j : Fin (n + 1), ((-1 : ℂ) ^ (j : ℕ)) • (ins j (oneV (f : L2 d L 1)) (ψ : L2 d L n),
      ins j (oneV (f : L2 d L 1)) ((χ : L2 d L n) + lam • (ψ : L2 d L n))) ∈ weakGraph m (n + 1) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ins_mem_weakGraph m j hf hψ)
  have h' := Submodule.smul_mem _ ((Real.sqrt (n + 1) : ℂ)⁻¹) h
  convert h' using 1
  refine Prod.ext ?_ ?_
  · rw [Prod.smul_fst, Prod.fst_sum]
    exact (coe_creS _ _).trans (by rw [alt_apply]; rfl)
  · rw [Prod.smul_snd, Prod.snd_sum]
    exact (coe_creS _ _).trans (by rw [alt_apply]; rfl)

end NYMomentum.I

end
