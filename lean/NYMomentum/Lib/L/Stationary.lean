module

public import NYMomentum.Lib.L.Average
public import NYMomentum.Lib.L.Bounds
public import NYMomentum.Lib.L.Energy
public import NYMomentum.Lib.L.Joint

/-!
# Gibbs states of `β(H - α·P - μ𝒩)` are stationary

In the joint eigenbasis of `H` and the total momentum the density matrix is diagonal, and the propagator acts by
phases.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.L

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- `e^{-K}` in an arbitrary eigenbasis of `K = β(H - α·P - μ𝒩)`. -/
theorem negExp_in_basis {β : ℝ} (hβ : 0 < β) (W : Interaction d R) (μ : ℝ) (α : Space d) {κ : Type}
    (b : HilbertBasis κ ℂ (sector d L n)) (lam : κ → ℝ)
    (hb : ∀ k, (b k, (lam k : ℂ) • b k) ∈ (homK W L β μ α n).graph)
    {B : sector d L n →L[ℂ] sector d L n} (hB : IsNegExp _ (isSelfAdjoint_homK W L hβ μ α n) B) :
    (∀ k, B (b k) = ((Real.exp (-lam k) : ℝ) : ℂ) • b k) ∧
      B.positiveTrace = ∑' k, ENNReal.ofReal (Real.exp (-lam k)) := by
  have hB' := (isNegExp_congr (homK_eq_localK_apply W hβ μ α n) _
    (isSelfAdjoint_localK hβ W (I.constM L β μ α) n) B).1 hB
  obtain ⟨c, hc⟩ := I.exists_lower hβ W (I.constM L β μ α) n
  have hb' (k : κ) : ∃ hk : b k ∈ (localK W (I.constM L β μ α) n).domain,
      localK W (I.constM L β μ α) n ⟨b k, hk⟩ = (lam k : ℂ) • b k := by
    have h := hb k
    rw [homK_eq_localK_apply W hβ] at h
    obtain ⟨u, hu, h'⟩ := (LinearPMap.mem_graph_iff _).1 h
    obtain ⟨x, hx⟩ := u
    change x = b k at hu
    subst hu
    exact ⟨hx, h'⟩
  refine ⟨fun k => ?_, C.positiveTrace_isNegExp _ hc hB' b lam hb'⟩
  obtain ⟨hk, h⟩ := hb' k
  exact C.isNegExp_apply_eigenvector _ hc hB' hk h

/-- A grand-canonical state in an arbitrary eigenbasis. -/
theorem grand_in_basis {β : ℝ} (hβ : 0 < β) (W : Interaction d R) (μ : ℝ) (α : Space d)
    {κ : ℕ → Type} (b : ∀ n, HilbertBasis (κ n) ℂ (sector d L n)) (lam : (Σ n, κ n) → ℝ)
    (hb : ∀ i : Σ n, κ n, (b i.1 i.2, (lam i : ℂ) • b i.1 i.2) ∈ (homK W L β μ α i.1).graph)
    {Γ : DensityMatrix d L}
    (h : IsGrandCanonical (homK W L β μ α) (isSelfAdjoint_homK W L hβ μ α) Γ) :
    ∃ Z > 0, HasSum (fun i => Real.exp (-lam i)) Z ∧ ∀ i : Σ n, κ n,
      Γ.op (lp.single 2 i.1 (b i.1 i.2)) =
        ((Real.exp (-lam i) / Z : ℝ) : ℂ) • (lp.single 2 i.1 (b i.1 i.2) : Fock d L) := by
  obtain ⟨B, hB, hZ, hΓ⟩ := h
  have hbB (n : ℕ) := negExp_in_basis hβ W μ α (b n) (fun k => lam ⟨n, k⟩) (fun k => hb ⟨n, k⟩) (hB n)
  have hE : ∑' n, (B n).positiveTrace = ∑' i : Σ n, κ n, ENNReal.ofReal (Real.exp (-lam i)) := by
    rw [tsum_sigma fun (n : ℕ) (k : κ n) => ENNReal.ofReal (Real.exp (-lam ⟨n, k⟩))]
    exact tsum_congr fun n => (hbB n).2
  have hZ0 : 0 < (∑' n, (B n).positiveTrace).toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 => op_ne_zero Γ ?_
    refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun k => ?_)
    rw [hΓ, ← h0, inv_zero, Complex.ofReal_zero, zero_smul]
    rfl
  have hs : HasSum (fun i => Real.exp (-lam i)) (∑' n, (B n).positiveTrace).toReal := by
    have h1 : ∑' i, ENNReal.ofReal (Real.exp (-lam i)) ≠ ∞ := hE ▸ hZ
    have h2 := (ENNReal.summable_toReal h1).hasSum
    rw [← ENNReal.tsum_toReal_eq fun i => ENNReal.ofReal_ne_top, ← hE] at h2
    exact h2.congr_fun fun i => (ENNReal.toReal_ofReal (Real.exp_pos _).le).symm
  refine ⟨_, hZ0, hs, fun i => op_single_of ?_ fun k hk => ?_⟩
  · rw [hΓ, lp.single_apply_self, (hbB i.1).1 i.2, smul_smul, ← Complex.ofReal_mul, inv_mul_eq_div]
  · rw [hΓ, lp.single_apply_ne _ _ _ hk, map_zero, smul_zero]

/-- A canonical state is diagonal in an arbitrary eigenbasis. -/
theorem canonical_in_basis {β : ℝ} (hβ : 0 < β) (W : Interaction d R) (μ : ℝ) (α : Space d)
    {κ : ℕ → Type} (b : ∀ n, HilbertBasis (κ n) ℂ (sector d L n)) (lam : (Σ n, κ n) → ℝ)
    (hb : ∀ i : Σ n, κ n, (b i.1 i.2, (lam i : ℂ) • b i.1 i.2) ∈ (homK W L β μ α i.1).graph)
    {N : ℕ} {Γ : DensityMatrix d L}
    (h : IsCanonical (homK W L β μ α) (isSelfAdjoint_homK W L hβ μ α) N Γ) (i : Σ n, κ n) :
    ∃ c : ℂ, Γ.op (lp.single 2 i.1 (b i.1 i.2)) = c • (lp.single 2 i.1 (b i.1 i.2) : Fock d L) := by
  obtain ⟨B, hB, -, hΓ⟩ := h
  obtain ⟨n, k⟩ := i
  by_cases hn : n = N
  · subst hn
    have h1 := (negExp_in_basis hβ W μ α (b n) (fun k => lam ⟨n, k⟩) (fun k => hb ⟨n, k⟩) hB).1 k
    refine ⟨((B.positiveTrace.toReal⁻¹ : ℝ) : ℂ) * ((Real.exp (-lam ⟨n, k⟩) : ℝ) : ℂ),
      op_single_of ?_ fun j hj => (hΓ _).2 j hj⟩
    rw [(hΓ _).1, lp.single_apply_self, h1, smul_smul]
  · refine ⟨0, op_single_of ?_ fun j hj => ?_⟩
    · rw [(hΓ _).2 n hn, zero_smul]
    · by_cases hj' : j = N
      · subst hj'
        rw [(hΓ _).1, lp.single_apply_ne _ _ _ hj, map_zero, smul_zero]
      · exact (hΓ _).2 j hj'

/-- A density matrix which is diagonal in an eigenbasis of `H` is stationary. -/
theorem evolve_of_diagonal (W : Interaction d R) (Γ : DensityMatrix d L) {κ : ℕ → Type}
    (b : ∀ n, HilbertBasis (κ n) ℂ (sector d L n)) {e : (Σ n, κ n) → ℝ}
    (hgr : ∀ i : Σ n, κ n, (b i.1 i.2, (e i : ℂ) • b i.1 i.2) ∈ (hamiltonianN W L i.1).graph)
    (hd : ∀ i : Σ n, κ n, ∃ c : ℂ, Γ.op (lp.single 2 i.1 (b i.1 i.2)) =
      c • (lp.single 2 i.1 (b i.1 i.2) : Fock d L)) (t : ℝ) : Γ.evolve W t = Γ := by
  refine density_ext ?_
  obtain ⟨f, hf⟩ := exists_fockBasis_of b
  refine ContinuousLinearMap.ext_on (s := Set.range f)
    ((Submodule.dense_iff_topologicalClosure_eq_top).2 f.dense_span) ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := hd i
  have h1 (s : ℝ) : propagator W s (lp.single 2 i.1 (b i.1 i.2) : Fock d L) =
      TauCeti.BoundedBorelFunction.expSymbol (-s) (e i) • (lp.single 2 i.1 (b i.1 i.2) : Fock d L) :=
    integral_single (isSelfAdjoint_hamiltonianN W) _ (hgr i)
  have h2 : propagator W t (propagator W (-t) (lp.single 2 i.1 (b i.1 i.2) : Fock d L)) =
      (lp.single 2 i.1 (b i.1 i.2) : Fock d L) := by
    rw [← ContinuousLinearMap.comp_apply, ← A.propagator_add, add_neg_cancel, A.propagator_zero]
    rfl
  rw [hf, E.evolve_op, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [h1, map_smul] at h2
  rw [h1, map_smul, hc, map_smul, map_smul, smul_comm, h2]

/-- A joint eigenbasis in all sectors. -/
theorem exists_joint_basis (W : Interaction d R) (L : ℝ) [Fact (0 < L)] :
    ∃ (κ : ℕ → Type) (b : ∀ n, HilbertBasis (κ n) ℂ (sector d L n)) (e : (Σ n, κ n) → ℝ)
      (Q : (Σ n, κ n) → Mode d), ∀ i : Σ n, κ n, b i.1 i.2 ∈ jointSpace W L i.1 (e i) (Q i) := by
  choose κ b e Q h using exists_joint_eigenbasis (d := d) (L := L) W
  exact ⟨κ, b, fun i => e i.1 i.2, fun i => Q i.1 i.2, fun i => h i.1 i.2⟩

/-- Grand-canonical states of `β(H - α·P - μ𝒩)` are stationary. -/
theorem evolve_homK_grand {β : ℝ} (hβ : 0 < β) (W : Interaction d R) (μ : ℝ) (α : Space d)
    {Γ : DensityMatrix d L}
    (h : IsGrandCanonical (homK W L β μ α) (isSelfAdjoint_homK W L hβ μ α) Γ) (t : ℝ) :
    Γ.evolve W t = Γ := by
  obtain ⟨κ, b, e, Q, hb⟩ := exists_joint_basis W L
  obtain ⟨Z, -, -, hop⟩ := grand_in_basis hβ W μ α b _ (fun i => mem_graph_homK_of_joint (hb i) β μ α) h
  exact evolve_of_diagonal W Γ b (fun i => (mem_jointSpace.1 (hb i)).1) (fun i => ⟨_, hop i⟩) t

/-- Canonical states of `β(H - α·P - μ𝒩)` are stationary. -/
theorem evolve_homK_canonical {β : ℝ} (hβ : 0 < β) (W : Interaction d R) (μ : ℝ) (α : Space d)
    {N : ℕ} {Γ : DensityMatrix d L}
    (h : IsCanonical (homK W L β μ α) (isSelfAdjoint_homK W L hβ μ α) N Γ) (t : ℝ) :
    Γ.evolve W t = Γ := by
  obtain ⟨κ, b, e, Q, hb⟩ := exists_joint_basis W L
  exact evolve_of_diagonal W Γ b (fun i => (mem_jointSpace.1 (hb i)).1)
    (canonical_in_basis hβ W μ α b _ (fun i => mem_graph_homK_of_joint (hb i) β μ α) h) t

end NYMomentum.L

end
