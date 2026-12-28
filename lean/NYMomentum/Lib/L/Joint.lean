module

public import NYMomentum.Lib.L.Expect
public import NYMomentum.Lib.L.Peierls
public import NYMomentum.Lib.L.TotalMomentum

/-!
# Joint eigenbasis of the Hamiltonian and the total momentum

The closed subspaces `V_{e,Q}` of the vectors with `H v = e v` and total mode `Q` are pairwise orthogonal. Cutting
an eigenbasis of `H` to the total modes shows that they span. The resulting basis does not depend on
`(β, μ, α)` and diagonalizes `β(H - α·P - μ𝒩)` for all parameters.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.L

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The common eigenspace of energy `e` and total mode `Q`. -/
def jointSpace (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (n : ℕ) (e : ℝ) (Q : Mode d) :
    Submodule ℂ (sector d L n) where
  carrier := {v | (v, (e : ℂ) • v) ∈ (hamiltonianN W L n).graph ∧
    ∀ K, ∑ j, K j ≠ Q → coeff (v : L2 d L n) K = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨?_, fun K hK => ?_⟩
    · rw [smul_add]; exact Submodule.add_mem _ ha hb
    · rw [show ((a + b : sector d L n) : L2 d L n) = (a : L2 d L n) + (b : L2 d L n) from rfl,
        C.coeff_add, ha' K hK, hb' K hK, add_zero]
  zero_mem' := by
    refine ⟨?_, fun K _ => C.coeff_zero K⟩
    rw [smul_zero]; exact Submodule.zero_mem _
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨?_, fun K hK => ?_⟩
    · rw [smul_comm]; exact Submodule.smul_mem _ c ha
    · rw [show ((c • a : sector d L n) : L2 d L n) = c • (a : L2 d L n) from rfl,
        C.coeff_smul, ha' K hK, mul_zero]

theorem mem_jointSpace {W : Interaction d R} {e : ℝ} {Q : Mode d} {v : sector d L n} :
    v ∈ jointSpace W L n e Q ↔ (v, (e : ℂ) • v) ∈ (hamiltonianN W L n).graph ∧
      ∀ K, ∑ j, K j ≠ Q → coeff (v : L2 d L n) K = 0 := Iff.rfl

theorem isClosed_jointSpace (W : Interaction d R) (e : ℝ) (Q : Mode d) :
    IsClosed (jointSpace W L n e Q : Set (sector d L n)) := by
  have h1 : IsClosed ((hamiltonianN W L n).graph : Set (sector d L n × sector d L n)) :=
    (isSelfAdjoint_hamiltonianN W n).isClosed
  have h2 : IsClosed {v : sector d L n | (v, (e : ℂ) • v) ∈ (hamiltonianN W L n).graph} :=
    h1.preimage (continuous_id.prodMk (continuous_const_smul (e : ℂ)))
  have h3 : IsClosed {v : sector d L n | ∀ K, ∑ j, K j ≠ Q → coeff (v : L2 d L n) K = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun K => isClosed_iInter fun _ =>
      isClosed_eq ((C.continuous_coeff K).comp continuous_subtypeVal) continuous_const
  exact h2.inter h3

theorem orthogonalFamily_jointSpace (W : Interaction d R) :
    OrthogonalFamily ℂ (fun p : ℝ × Mode d => jointSpace W L n p.1 p.2)
      fun p => (jointSpace W L n p.1 p.2).subtypeₗᵢ := by
  refine OrthogonalFamily.of_pairwise fun p q hpq v hv w hw => ?_
  obtain ⟨hv1, hv2⟩ := mem_jointSpace.1 hv
  obtain ⟨hw1, hw2⟩ := mem_jointSpace.1 hw
  by_cases h : p.2 = q.2
  · have h1 : p.1 ≠ q.1 := fun h1 => hpq (Prod.ext h1 h)
    obtain ⟨x, hx, hx'⟩ := (LinearPMap.mem_graph_iff _).1 hv1
    obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 hw1
    have h2 := (isSelfAdjoint_hamiltonianN W n).isFormalAdjoint x y
    rw [hx', hy', hx, hy, sec_inner_smul_right, sec_inner_smul_left, Complex.conj_ofReal] at h2
    have h3 : ((p.1 - q.1 : ℝ) : ℂ) * ⟪v, w⟫_ℂ = 0 := by
      push_cast; rw [sub_mul, h2, sub_self]
    rw [← inner_conj_symm, (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast sub_ne_zero.2 h1), map_zero]
  · change ⟪(w : L2 d L n), (v : L2 d L n)⟫_ℂ = 0
    rw [inner_eq_tsum_coeff]
    refine (tsum_congr fun K => ?_).trans tsum_zero
    by_cases h1 : ∑ j, K j = p.2
    · rw [hw2 K (h1.trans_ne h), map_zero, zero_mul]
    · rw [hv2 K h1, mul_zero]

/-- The cut of an eigenvector is in the joint eigenspace. -/
theorem cut_mem_jointSpace (W : Interaction d R) {e : ℝ} {v f : sector d L n} {Q : Mode d}
    (hv : (v, (e : ℂ) • v) ∈ (hamiltonianN W L n).graph)
    (hf : ∀ K, coeff (f : L2 d L n) K =
      open Classical in if ∑ j, K j = Q then coeff (v : L2 d L n) K else 0) :
    f ∈ jointSpace W L n e Q := by
  refine mem_jointSpace.2 ⟨?_, fun K hK => by rw [hf, ite_eq_right hK]⟩
  rw [graph_hamiltonianN] at hv ⊢
  intro K
  have h1 := hv K
  rw [show (((e : ℂ) • v : sector d L n) : L2 d L n) = (e : ℂ) • (v : L2 d L n) from rfl,
    C.coeff_smul, A.integral_pot_eq_coeff] at h1
  rw [show (((e : ℂ) • f : sector d L n) : L2 d L n) = (e : ℂ) • (f : L2 d L n) from rfl,
    C.coeff_smul, A.integral_pot_eq_coeff]
  by_cases hK : ∑ j, K j = Q
  · have h2 : coeff (A.mulPot W 1 ((f : L2 d L n) - (v : L2 d L n))) K = 0 := by
      refine coeff_mulPot_eq_zero W 1 fun K' hK' => ?_
      rw [C.coeff_sub, hf, ite_eq_left (hK'.trans hK), sub_self]
    rw [map_sub, C.coeff_sub, sub_eq_zero] at h2
    rw [h2, hf, ite_eq_left hK]
    exact h1
  · have h2 : coeff (A.mulPot W 1 (f : L2 d L n)) K = 0 :=
      coeff_mulPot_eq_zero W 1 fun K' hK' => by
        rw [hf, ite_eq_right fun h => hK (hK'.symm.trans h)]
    rw [h2, hf, ite_eq_right hK]
    simp

/-- **A joint eigenbasis** of energy and total momentum. -/
theorem exists_joint_eigenbasis (W : Interaction d R) (n : ℕ) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ (sector d L n)) (e : κ → ℝ) (Q : κ → Mode d),
      ∀ k, b k ∈ jointSpace W L n (e k) (Q k) := by
  classical
  have hc (p : ℝ × Mode d) : CompleteSpace (jointSpace W L n p.1 p.2) :=
    (isClosed_jointSpace W p.1 p.2).completeSpace_coe
  choose w c _ using fun p : ℝ × Mode d => exists_hilbertBasis ℂ (jointSpace W L n p.1 p.2)
  have ho := (orthogonalFamily_jointSpace (L := L) (n := n) W).orthonormal_sigma_orthonormal
    fun p => (c p).orthonormal
  have hsp : (Submodule.span ℂ (Set.range fun a : Σ p : ℝ × Mode d, w p =>
      (jointSpace W L n a.1.1 a.1.2).subtypeₗᵢ (c a.1 a.2)))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun g hg => ?_
    have h1 (p : ℝ × Mode d) (x : jointSpace W L n p.1 p.2) : ⟪(x : sector d L n), g⟫_ℂ = 0 := by
      have h2 : HasSum (fun i => (c p).repr x i • ((c p i : jointSpace W L n p.1 p.2) : sector d L n))
          (x : sector d L n) := ((c p).hasSum_repr x).mapL (jointSpace W L n p.1 p.2).subtypeL
      have h3 := h2.mapL (innerSL ℂ g)
      have h4 : ⟪g, (x : sector d L n)⟫_ℂ = 0 := by
        refine h3.unique (hasSum_zero.congr_fun fun i => ?_)
        have h5 : ⟪g, ((c p i : jointSpace W L n p.1 p.2) : sector d L n)⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal' _ _).1 hg _ (Submodule.subset_span ⟨⟨p, i⟩, rfl⟩)
        rw [innerSL_apply_apply, sec_inner_smul_right, h5, mul_zero]
      rw [← inner_conj_symm, h4, map_zero]
    obtain ⟨κ, b, lam, hgr⟩ := exists_basis_homK (L := L) W 0
    have h5 (Q : Mode d) (f : sector d L n) (hf : ∀ K, coeff (f : L2 d L n) K =
        if ∑ j, K j = Q then coeff (g : L2 d L n) K else 0) : f = 0 := by
      refine inner_self_eq_zero (𝕜 := ℂ).1 ?_
      rw [← (b n).tsum_inner_mul_inner f f]
      refine (tsum_congr fun k => ?_).trans tsum_zero
      refine mul_eq_zero_of_right _ ?_
      obtain ⟨u, hu⟩ := exists_cut (b n k) Q
      have h6 := h1 (_, Q) ⟨u, cut_mem_jointSpace W (mem_graph_hamiltonianN (hgr ⟨n, k⟩)) hu⟩
      rw [← h6]
      change ⟪(b n k : L2 d L n), (f : L2 d L n)⟫_ℂ = ⟪(u : L2 d L n), (g : L2 d L n)⟫_ℂ
      rw [inner_eq_tsum_coeff, inner_eq_tsum_coeff]
      refine tsum_congr fun K => ?_
      rw [hf, hu]
      split_ifs <;> simp
    refine Subtype.ext (C.ext_coeff fun K => ?_)
    obtain ⟨f, hf⟩ := exists_cut g (∑ j, K j)
    have h7 := hf K
    rw [h5 _ f (fun K => (hf K).trans (by congr)), ite_eq_left rfl] at h7
    exact h7.symm
  refine ⟨Σ p : ℝ × Mode d, w p, HilbertBasis.mkOfOrthogonalEqBot ho hsp, fun a => a.1.1,
    fun a => a.1.2, fun a => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (c a.1 a.2).2

/-- The joint eigenvectors diagonalize `β(H - α·P - μ𝒩)`. -/
theorem mem_graph_homK_of_joint {W : Interaction d R} {e : ℝ} {Q : Mode d} {v : sector d L n}
    (h : v ∈ jointSpace W L n e Q) (β μ : ℝ) (α : Space d) :
    (v, ((β * (e - ⟪α, momentum L Q⟫_ℝ - μ * n) : ℝ) : ℂ) • v) ∈ (homK W L β μ α n).graph := by
  obtain ⟨h1, h2⟩ := mem_jointSpace.1 h
  rw [graph_hamiltonianN] at h1
  rw [graph_homK]
  intro K
  have h3 := h1 K
  rw [show (((e : ℂ) • v : sector d L n) : L2 d L n) = (e : ℂ) • (v : L2 d L n) from rfl,
    C.coeff_smul, A.integral_pot_eq_coeff] at h3
  have h4 : coeff (A.mulPot W β (v : L2 d L n)) K = (β : ℂ) * coeff (A.mulPot W 1 (v : L2 d L n)) K := by
    rw [← A.integral_pot_eq_coeff, ← A.integral_pot_eq_coeff, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    beta_reduce; push_cast; ring
  rw [show ((((β * (e - ⟪α, momentum L Q⟫_ℝ - μ * n) : ℝ) : ℂ) • v : sector d L n) : L2 d L n) =
    ((β * (e - ⟪α, momentum L Q⟫_ℝ - μ * n) : ℝ) : ℂ) • (v : L2 d L n) from rfl,
    C.coeff_smul, A.integral_pot_eq_coeff, h4]
  by_cases hK : ∑ j, K j = Q
  · have h5 : ∑ j, ⟪α, momentum L (K j)⟫_ℝ = ⟪α, momentum L Q⟫_ℝ := by
      rw [← inner_sum, momentum_sum, hK]
    beta_reduce at h3 ⊢
    rw [Finset.sum_sub_distrib, h5]
    push_cast at h3 ⊢
    linear_combination (β : ℂ) * h3
  · beta_reduce at h3 ⊢
    rw [h2 K hK] at h3 ⊢
    linear_combination (β : ℂ) * h3

end NYMomentum.L

end
