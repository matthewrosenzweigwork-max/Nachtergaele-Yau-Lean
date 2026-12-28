module

public import NYMomentum.Lib.H.Pure
public import NYMomentum.Lib.A.PropagatorSector
public import NYMomentum.Lib.E.Mix
public import NYMomentum.Lib.L.State
public import NYMomentum.Defs.DensityMatrixExpect
public import NYMomentum.Support.GraphHamiltonianN
public import NYMomentum.Support.GraphHomK

/-!
# The energy expectation in an eigenbasis (tex 2056-2061)

For an orthonormal eigenbasis of the sector operators `A_n` with eigenvalues `λ_i`, the truncated traces
are `∑_i λ_i 1_{|λ_i| ≤ m} ⟨b_i, Γ b_i⟩`. If `λ ≥ 0` then `expect` is the sum `∑ λ_i ⟨b_i, Γ b_i⟩`. For
`A = H + B𝒩` the diagonal elements do not change under the evolution, which is the conservation of energy.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.L

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- The diagonal element `⟨ψ, Γ ψ⟩` of a sector vector. -/
def occ (Γ : DensityMatrix d L) (ψ : sector d L n) : ℝ :=
  (⟪(lp.single 2 n ψ : Fock d L), Γ.op (lp.single 2 n ψ)⟫_ℂ).re

theorem occ_nonneg (Γ : DensityMatrix d L) (ψ : sector d L n) : 0 ≤ occ Γ ψ :=
  Γ.pos.re_inner_nonneg_right _

theorem inner_op_single (Γ : DensityMatrix d L) (ψ : sector d L n) :
    ⟪(lp.single 2 n ψ : Fock d L), Γ.op (lp.single 2 n ψ)⟫_ℂ = (occ Γ ψ : ℂ) :=
  (Complex.conj_eq_iff_re.1 (by
    rw [inner_conj_symm]
    exact Γ.pos.isSelfAdjoint.isSymmetric.apply_clm _ _)).symm

/-- The functional calculus on an eigenvector of a sector. -/
theorem integral_single {A : SectorOps d L} (hA : ∀ n, IsSelfAdjoint (A n))
    (f : TauCeti.BoundedBorelFunction ℝ) {ψ : sector d L n} {r : ℝ}
    (h : (ψ, (r : ℂ) • ψ) ∈ (A n).graph) :
    ((fockGraph A).toLinearPMap.spectralPVM (isSelfAdjoint_fockGraph A hA)).integral f
      (lp.single 2 n ψ : Fock d L) = f r • (lp.single 2 n ψ : Fock d L) := by
  obtain ⟨u, hu, h'⟩ := (LinearPMap.mem_graph_iff _).1 h
  have hu' : (u : sector d L n) = ψ := hu
  refine op_single_of ?_ fun k hk => ?_
  · rw [NYMomentum.A.integral_spectralPVM_fock_apply A hA, lp.single_apply_self, ← hu']
    exact LinearPMap.spectralPVM_integral_apply_of_apply_eq_smul (hA n) f u (h'.trans (by rw [← hu']))
  · rw [NYMomentum.A.integral_spectralPVM_fock_apply A hA, lp.single_apply_ne _ _ _ hk, map_zero]

variable {A : SectorOps d L} {κ : ℕ → Type} (b : ∀ n, HilbertBasis (κ n) ℂ (sector d L n))
  {lam : (Σ n, κ n) → ℝ}

/-- `∑_i ⟨b_i, Γ b_i⟩ = 1`. -/
theorem hasSum_occ (Γ : DensityMatrix d L) : HasSum (fun i : Σ n, κ n => occ Γ (b i.1 i.2)) 1 := by
  obtain ⟨e, he⟩ := exists_fockBasis_of b
  have h : ∑' i : Σ n, κ n, ENNReal.ofReal (occ Γ (b i.1 i.2)) = 1 := by
    rw [← Γ.trace_one, Γ.pos.positiveTrace_eq_tsum e]
    exact tsum_congr fun i => by rw [he]; rfl
  have hs : Summable fun i : Σ n, κ n => occ Γ (b i.1 i.2) :=
    (ENNReal.summable_toReal (h.trans_ne ENNReal.one_ne_top)).congr fun i =>
      ENNReal.toReal_ofReal (occ_nonneg _ _)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => occ_nonneg _ _) hs, ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun i => occ_nonneg _ _) zero_le_one] at h
  exact h ▸ hs.hasSum

/-- The truncated eigenvalue. -/
def cut (m : ℕ) (r : ℝ) : ℝ := if |r| ≤ m then r else 0

theorem abs_cut_le (m : ℕ) (r : ℝ) : |cut m r| ≤ m := by
  unfold cut; split_ifs with h
  · exact h
  · simp

theorem summable_cut (Γ : DensityMatrix d L) (m : ℕ) :
    Summable fun i : Σ n, κ n => cut m (lam i) * occ Γ (b i.1 i.2) :=
  ((hasSum_occ b Γ).summable.mul_left (m : ℝ)).of_norm_bounded fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (occ_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (abs_cut_le m _) (occ_nonneg _ _)

/-- The expectation in an eigenbasis. -/
theorem expect_eq_iSup (hA : ∀ n, IsSelfAdjoint (A n))
    (hgr : ∀ i : Σ n, κ n, (b i.1 i.2, (lam i : ℂ) • b i.1 i.2) ∈ (A i.1).graph)
    (Γ : DensityMatrix d L) :
    Γ.expect A hA = ⨆ m : ℕ, ENNReal.ofReal (∑' i, cut m (lam i) * occ Γ (b i.1 i.2)) := by
  obtain ⟨e, he⟩ := exists_fockBasis_of b
  rw [DensityMatrix.expect]
  refine iSup_congr fun m => ?_
  congr 1
  have h1 := ContinuousLinearMap.hasSum_inner_apply_trace e (I.op_comp_mem Γ
    (((fockGraph A).toLinearPMap.spectralPVM (isSelfAdjoint_fockGraph A hA)).integral
      (TauCeti.BoundedBorelFunction.truncate (fun s : ℝ => (s : ℂ)) (by fun_prop) m)))
  have h2 := Complex.hasSum_re h1
  refine (h2.congr_fun fun i => ?_).tsum_eq.symm
  rw [he, ContinuousLinearMap.comp_apply, integral_single hA _ (hgr i), map_smul, inner_smul_right,
    inner_op_single, TauCeti.BoundedBorelFunction.coe_truncate, cut]
  by_cases h : |lam i| ≤ m
  · rw [Set.indicator_of_mem (by simpa using h), ite_eq_left h, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [Set.indicator_of_notMem (by simpa using h), ite_eq_right h, zero_mul, zero_mul, Complex.zero_re]

/-- For nonnegative eigenvalues the expectation is the sum of the series. -/
theorem expect_eq_tsum (hA : ∀ n, IsSelfAdjoint (A n))
    (hgr : ∀ i : Σ n, κ n, (b i.1 i.2, (lam i : ℂ) • b i.1 i.2) ∈ (A i.1).graph)
    (hlam : ∀ i, 0 ≤ lam i) (Γ : DensityMatrix d L) :
    Γ.expect A hA = ∑' i, ENNReal.ofReal (lam i * occ Γ (b i.1 i.2)) := by
  rw [expect_eq_iSup b hA hgr]
  have hc (m : ℕ) (i : Σ n, κ n) : 0 ≤ cut m (lam i) ∧ cut m (lam i) ≤ lam i := by
    unfold cut; split_ifs
    · exact ⟨hlam i, le_rfl⟩
    · exact ⟨le_rfl, hlam i⟩
  have h1 (m : ℕ) : ENNReal.ofReal (∑' i, cut m (lam i) * occ Γ (b i.1 i.2)) =
      ∑' i, ENNReal.ofReal (cut m (lam i) * occ Γ (b i.1 i.2)) :=
    ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hc m i).1 (occ_nonneg _ _)) (summable_cut b Γ m)
  simp only [h1]
  refine le_antisymm (iSup_le fun m => _root_.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hc m i).2 (occ_nonneg _ _))) ?_
  rw [_root_.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  obtain ⟨m, hm⟩ := exists_nat_ge (∑ i ∈ s, lam i)
  refine le_iSup_of_le m (le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    (_root_.sum_le_tsum s))
  have h2 : |lam i| ≤ m := by
    rw [abs_of_nonneg (hlam i)]
    exact (Finset.single_le_sum (fun j _ => hlam j) hi).trans hm
  rw [cut, ite_eq_left h2]

/-- Eigenvectors of `β(H - μ𝒩)` are eigenvectors of `H`. -/
theorem mem_graph_hamiltonianN {W : Interaction d R} {B r : ℝ} {ψ : sector d L n}
    (h : (ψ, (r : ℂ) • ψ) ∈ (homK W L 1 (-B) 0 n).graph) :
    (ψ, ((r - B * n : ℝ) : ℂ) • ψ) ∈ (hamiltonianN W L n).graph := by
  rw [graph_homK] at h
  rw [graph_hamiltonianN]
  intro K
  have h1 := h K
  rw [show (((r : ℂ) • ψ : sector d L n) : L2 d L n) = (r : ℂ) • (ψ : L2 d L n) from rfl,
    C.coeff_smul] at h1
  rw [show ((((r - B * n : ℝ) : ℂ) • ψ : sector d L n) : L2 d L n) =
    ((r - B * n : ℝ) : ℂ) • (ψ : L2 d L n) from rfl, C.coeff_smul]
  simp only [inner_zero_left, sub_zero] at h1
  push_cast at h1 ⊢
  linear_combination h1

/-- The diagonal elements in eigenvectors of `H` are conserved. -/
theorem occ_evolve (W : Interaction d R) (Γ : DensityMatrix d L) (t : ℝ) {ψ : sector d L n} {r : ℝ}
    (h : (ψ, (r : ℂ) • ψ) ∈ (hamiltonianN W L n).graph) : occ (Γ.evolve W t) ψ = occ Γ ψ := by
  have h1 : propagator W (-t) (lp.single 2 n ψ : Fock d L) =
      TauCeti.BoundedBorelFunction.expSymbol (-(-t)) r • (lp.single 2 n ψ : Fock d L) :=
    integral_single (isSelfAdjoint_hamiltonianN W) _ h
  rw [occ, occ, E.evolve_op, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, NYMomentum.A.adjoint_propagator, h1, map_smul, inner_smul_left,
    inner_smul_right, ← mul_assoc, Complex.conj_mul', TauCeti.BoundedBorelFunction.norm_expSymbol_apply]
  simp

/-- An eigenbasis of `H + B𝒩`. -/
theorem exists_basis_homK (W : Interaction d R) (B : ℝ) :
    ∃ (κ : ℕ → Type) (b : ∀ n, HilbertBasis (κ n) ℂ (sector d L n)) (lam : (Σ n, κ n) → ℝ),
      ∀ i : Σ n, κ n, (b i.1 i.2, (lam i : ℂ) • b i.1 i.2) ∈ (homK W L 1 (-B) 0 i.1).graph := by
  obtain ⟨κ, b, lam, h, -⟩ := exists_eigenbases one_pos W (I.constM L 1 (-B) (0 : Space d))
  exact ⟨κ, b, lam, fun i => by rw [homK_eq_localK_apply W one_pos]; exact h i⟩

/-- **Conservation of energy.** -/
theorem expect_evolve (W : Interaction d R) (B : ℝ) (Γ : DensityMatrix d L) (t : ℝ) :
    (Γ.evolve W t).expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) =
      Γ.expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) := by
  obtain ⟨κ, b, lam, hgr⟩ := exists_basis_homK (L := L) W B
  rw [expect_eq_iSup b _ hgr, expect_eq_iSup b _ hgr]
  simp only [fun i => occ_evolve W Γ t (mem_graph_hamiltonianN (hgr i))]

end NYMomentum.L

end
