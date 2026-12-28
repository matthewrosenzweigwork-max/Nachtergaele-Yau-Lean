module

public import NYMomentum.Lib.A.PropagatorSector
public import NYMomentum.Lib.E.AvgOp
public import NYMomentum.Lib.E.Mix

/-!
# Decomposition into sectors

The operators in the evolution equation conserve the particle number, so their expectations in a
density matrix are sums of expectations in vectors of the sectors.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- The operator has no matrix elements between different sectors. -/
def OD (X : Op d L) : Prop := ∀ (n n' : ℕ) (ψ : sector d L n) (φ : sector d L n'), n ≠ n' →
  ⟪(lp.single 2 n ψ : Fock d L), X (lp.single 2 n' φ)⟫_ℂ = 0

/-- The operator lowers the particle number by `k`. -/
def Lower (k : ℕ) (X : Op d L) : Prop :=
  (∀ (n : ℕ) (ψ : sector d L (n + k)), ∃ φ : sector d L n,
    X (lp.single 2 (n + k) ψ : Fock d L) = lp.single 2 n φ) ∧
  ∀ n < k, ∀ ψ : sector d L n, X (lp.single 2 n ψ : Fock d L) = 0

/-- An annihilation operator lowers the particle number by one. -/
theorem lower_annihilation (f : H1 d L) : Lower 1 (annihilation f) := by
  refine ⟨fun n ψ => ⟨annS n f ψ, annihilation_single_succ f ψ⟩, fun n hn ψ => ?_⟩
  obtain rfl : n = 0 := by omega
  exact annihilation_single_zero f ψ

/-- Composition with an annihilation operator. -/
theorem Lower.comp {k : ℕ} {X : Op d L} (hX : Lower k X) (f : H1 d L) :
    Lower (k + 1) (X ∘L annihilation f) := by
  refine ⟨fun n ψ => ?_, fun n hn ψ => ?_⟩
  · obtain ⟨φ, hφ⟩ := hX.1 n (annS (n + k) f ψ)
    exact ⟨φ, (congrArg X (annihilation_single_succ f ψ)).trans hφ⟩
  · rcases n with _ | n
    · exact (congrArg X (annihilation_single_zero f ψ)).trans (map_zero X)
    · exact (congrArg X (annihilation_single_succ f ψ)).trans (hX.2 n (by omega) _)

/-- Sums. -/
theorem Lower.add {k : ℕ} {X Y : Op d L} (hX : Lower k X) (hY : Lower k Y) : Lower k (X + Y) := by
  refine ⟨fun n ψ => ?_, fun n hn ψ => ?_⟩
  · obtain ⟨φ, hφ⟩ := hX.1 n ψ
    obtain ⟨φ', hφ'⟩ := hY.1 n ψ
    refine ⟨φ + φ', ?_⟩
    change X _ + Y _ = _
    rw [hφ, hφ']
    exact (map_add (A.sectorIncl d L n) φ φ').symm
  · change X _ + Y _ = 0
    rw [hX.2 n hn, hY.2 n hn, add_zero]

/-- Multiples. -/
theorem Lower.smul {k : ℕ} {X : Op d L} (hX : Lower k X) (c : ℂ) : Lower k (c • X) := by
  refine ⟨fun n ψ => ?_, fun n hn ψ => ?_⟩
  · obtain ⟨φ, hφ⟩ := hX.1 n ψ
    refine ⟨c • φ, ?_⟩
    change c • X _ = _
    rw [hφ]
    exact (map_smul (A.sectorIncl d L n) c φ).symm
  · change c • X _ = 0
    rw [hX.2 n hn, smul_zero]

/-- Vectors of different sectors are orthogonal. -/
theorem inner_single_ne {n n' : ℕ} (h : n ≠ n') (ψ : sector d L n) (φ : sector d L n') :
    ⟪(lp.single 2 n ψ : Fock d L), lp.single 2 n' φ⟫_ℂ = 0 := by
  rw [inner_single, lp.single_apply_ne _ _ _ h, inner_zero_right]

/-- Matrix elements of `X† Y` between different sectors. -/
theorem Lower.inner_eq_zero {k : ℕ} {X Y : Op d L} (hX : Lower k X) (hY : Lower k Y) {n n' : ℕ}
    (h : n ≠ n') (ψ : sector d L n) (φ : sector d L n') :
    ⟪X (lp.single 2 n ψ : Fock d L), Y (lp.single 2 n' φ)⟫_ℂ = 0 := by
  by_cases hn : n < k
  · rw [hX.2 n hn, inner_zero_left]
  by_cases hn' : n' < k
  · rw [hY.2 n' hn', inner_zero_right]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn')
  obtain ⟨u, hu⟩ := hX.1 a ψ
  obtain ⟨v, hv⟩ := hY.1 b φ
  rw [hu, hv, inner_single_ne (by omega)]

/-- `a(g₂) a(g₁)` lowers the particle number by two. -/
theorem lower_GG (g₁ g₂ : Cc d) (y : Torus d L) : Lower 2 (GG L g₁ g₂ y) :=
  (lower_annihilation _).comp _

/-- The operator of the pair function conserves the particle number. -/
theorem OD_pOp (f₁ f₂ g₁ g₂ : Cc d) : OD (pOp L f₁ f₂ g₁ g₂) := by
  intro n n' ψ φ h
  rw [inner_pOp]
  simp only [(lower_GG g₁ g₂ _).inner_eq_zero (lower_GG f₁ f₂ _) h, integral_zero]

/-- The operator of the pair function vanishes on the sectors with less than two particles. -/
theorem pOp_low (f₁ f₂ g₁ g₂ : Cc d) {n : ℕ} (hn : n < 2) (ψ : sector d L n) :
    ⟪(lp.single 2 n ψ : Fock d L), pOp L f₁ f₂ g₁ g₂ (lp.single 2 n ψ)⟫_ℂ = 0 := by
  rw [inner_pOp]
  simp only [(lower_GG g₁ g₂ _).2 n hn, inner_zero_left, integral_zero]

/-- Matrix elements of `opPT`. -/
theorem inner_opPT_eq (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (z : Space d) (y : Torus d L)
    (h : H1 d L) (u v : Fock d L) : ⟪u, opPT L W f₁ f₂ g₁ g₂ z y h v⟫_ℂ =
      ⟪GG L g₁ g₂ y u, (Mp L W f₁ f₂ z y ∘L ah y h) v⟫_ℂ +
        ⟪(GG L g₁ g₂ y ∘L ah y h) u, (Mt L W f₁ f₂ z y ∘L ah y h) v⟫_ℂ := by
  rw [opPT]
  change ⟪u, (GG L g₁ g₂ y).adjoint ((Mp L W f₁ f₂ z y ∘L ah y h) v) +
    (GG L g₁ g₂ y ∘L ah y h).adjoint ((Mt L W f₁ f₂ z y ∘L ah y h) v)⟫_ℂ = _
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]

/-- The operator of the mollified terms conserves the particle number. -/
theorem OD_tOp (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : Cc d) (r : ℝ) : OD (tOp L W φ η f₁ f₂ g₁ g₂ r) := by
  intro n n' ψ χ h
  rw [← matF_apply, apply_tOp]
  have h1 : ∀ (z : Space d) (y : Torus d L), matF (lp.single 2 n ψ : Fock d L) (lp.single 2 n' χ)
      (opPT L W f₁ f₂ g₁ g₂ z y (hη L φ η z)) = 0 := by
    intro z y
    have a1 : Lower 2 (Mp L W f₁ f₂ z y ∘L ah y (hη L φ η z)) :=
      ((lower_annihilation _).smul _).comp _
    have a2 : Lower 3 (Mt L W f₁ f₂ z y ∘L ah y (hη L φ η z)) :=
      (((lower_annihilation _).comp _).add ((lower_annihilation _).comp _)).comp _
    have a3 : Lower 3 (GG L g₁ g₂ y ∘L ah y (hη L φ η z)) := (lower_GG g₁ g₂ y).comp _
    rw [matF_apply, inner_opPT_eq, (lower_GG g₁ g₂ y).inner_eq_zero a1 h,
      a3.inner_eq_zero a2 h, add_zero]
  simp only [h1, integral_zero]

/-- The mollified terms vanish on the sectors with less than two particles. -/
theorem tOp_low (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : Cc d) (r : ℝ) {n : ℕ} (hn : n < 2) (ψ : sector d L n) :
    ⟪(lp.single 2 n ψ : Fock d L), tOp L W φ η f₁ f₂ g₁ g₂ r (lp.single 2 n ψ)⟫_ℂ = 0 := by
  rw [← matF_apply, apply_tOp]
  have h1 : ∀ (z : Space d) (y : Torus d L), matF (lp.single 2 n ψ : Fock d L) (lp.single 2 n ψ)
      (opPT L W f₁ f₂ g₁ g₂ z y (hη L φ η z)) = 0 := by
    intro z y
    have h3 : (GG L g₁ g₂ y ∘L ah y (hη L φ η z)) (lp.single 2 n ψ : Fock d L) = 0 :=
      ((lower_GG g₁ g₂ y).comp _).2 n (by omega) ψ
    rw [matF_apply, inner_opPT_eq, (lower_GG g₁ g₂ y).2 n hn, h3, inner_zero_left, inner_zero_left,
      add_zero]
  simp only [h1, integral_zero]

/-- Occupation numbers conserve the particle number. -/
theorem OD_occupation (k : Mode d) : OD (occupation L k) := by
  intro n n' ψ φ h
  rw [occupation, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact (lower_annihilation _).inner_eq_zero (lower_annihilation _) h _ _

/-- Sums. -/
theorem OD.add {X Y : Op d L} (hX : OD X) (hY : OD Y) : OD (X + Y) := fun n n' ψ φ h => by
  rw [← matF_apply, map_add, matF_apply, matF_apply, hX n n' ψ φ h, hY n n' ψ φ h, add_zero]

/-- Multiples. -/
theorem OD.smul {X : Op d L} (hX : OD X) (c : ℂ) : OD (c • X) := fun n n' ψ φ h => by
  rw [← matF_apply, map_smul, matF_apply, hX n n' ψ φ h, smul_zero]

/-- Negatives. -/
theorem OD.neg {X : Op d L} (hX : OD X) : OD (-X) := fun n n' ψ φ h => by
  rw [← matF_apply, map_neg, matF_apply, hX n n' ψ φ h, neg_zero]

/-- Differences. -/
theorem OD.sub {X Y : Op d L} (hX : OD X) (hY : OD Y) : OD (X - Y) := fun n n' ψ φ h => by
  rw [← matF_apply, map_sub, matF_apply, matF_apply, hX n n' ψ φ h, hY n n' ψ φ h, sub_zero]

/-- Adjoints. -/
theorem OD.adjoint {X : Op d L} (hX : OD X) : OD (ContinuousLinearMap.adjoint X) :=
  fun n n' ψ φ h => by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, hX n' n φ ψ h.symm, map_zero]

/-- Expectations as sums over the sectors. -/
theorem OD.hasSum {X : Op d L} (hX : OD X) (v : Fock d L) :
    HasSum (fun n => ⟪(lp.single 2 n (v n) : Fock d L), X (lp.single 2 n (v n))⟫_ℂ) ⟪v, X v⟫_ℂ := by
  have h1 : HasSum (fun n => (lp.single 2 n (v n) : Fock d L)) v := lp.hasSum_single (by simp) v
  refine (((h1.mapL X).mapL (innerSL ℂ v))).congr_fun fun n => ?_
  change _ = ⟪v, X (lp.single 2 n (v n))⟫_ℂ
  have h2 : HasSum (fun n' => ⟪X (lp.single 2 n (v n)), (lp.single 2 n' (v n') : Fock d L)⟫_ℂ)
      ⟪X (lp.single 2 n (v n)), v⟫_ℂ := h1.mapL (innerSL ℂ (X (lp.single 2 n (v n))))
  have h3 : HasSum (fun n' => ⟪X (lp.single 2 n (v n)), (lp.single 2 n' (v n') : Fock d L)⟫_ℂ)
      ⟪X (lp.single 2 n (v n)), (lp.single 2 n (v n) : Fock d L)⟫_ℂ :=
    hasSum_single n fun n' hn' => by
      rw [← inner_conj_symm, hX n' n _ _ hn', map_zero]
  rw [← inner_conj_symm, h3.unique h2, inner_conj_symm]

end NYMomentum.E

end
