module

public import NYMomentum.Lib.N.SectorDiag
public import NYMomentum.Lib.I.FreeGas
public import NYMomentum.Lib.I.Existence
public import NYMomentum.Defs.InteractionPeriodic
public import NYMomentum.Defs.PairPotential
public import NYMomentum.Support.GraphHomK

/-!
# The box potential: `W_L ≡ 1`

`V_n = n(n-1)/2`, so `K_n` is the free operator shifted by a constant on every sector (tex 2741-2751).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.N

open B I

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

theorem sum_card_Ioi (n : ℕ) : ∑ i : Fin n, (Finset.Ioi i).card = n.choose 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range fun i => n - 1 - i, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id, Nat.choose_two_right]

/-- `V_n = n(n-1)/2` if `W_L ≡ 1`. -/
theorem pairPotential_of_periodic_eq_one (W : Interaction d R) (h1 : ∀ x, W.periodic L x = 1)
    (X : Config d L n) : pairPotential W X = (n.choose 2 : ℝ) := by
  simp only [pairPotential, h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Nat.cast_sum, sum_card_Ioi]

/-- The constant shift of the `n`-particle operator. -/
@[expose] noncomputable def shiftC (β : ℝ) (n : ℕ) : ℝ := β * (n.choose 2 : ℝ)

theorem shiftC_succ (β : ℝ) (n : ℕ) : shiftC β (n + 1) = shiftC β n + β * n := by
  simp only [shiftC, Nat.choose_succ_succ', Nat.choose_one_right, Nat.cast_add]
  ring

/-- The graph of `K_n` is the graph of the free operator shifted by `β n(n-1)/2`. -/
theorem mem_graph_box (W : Interaction d R) (h1 : ∀ x, W.periodic L x = 1) (β μ : ℝ)
    (u v : sector d L n) : (u, v) ∈ (homK W L β μ 0 n).graph ↔
      (u, v - ((shiftC β n : ℝ) : ℂ) • u) ∈ (homK (freeInteraction d) L β μ 0 n).graph := by
  rw [graph_homK, mem_graph_homK]
  refine forall_congr' fun K => ?_
  have h2 : (∫ X, conj (planeWave L K X) * ((β * pairPotential W X : ℝ) : ℂ) * (u : L2 d L n) X) =
      ((shiftC β n : ℝ) : ℂ) * coeff (u : L2 d L n) K := by
    rw [coeff, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun X => ?_)
    simp only [pairPotential_of_periodic_eq_one W h1 X, shiftC]
    ring
  have h3 : coeff ((v - ((shiftC β n : ℝ) : ℂ) • u : sector d L n) : L2 d L n) K =
      coeff (v : L2 d L n) K - ((shiftC β n : ℝ) : ℂ) * coeff (u : L2 d L n) K := by
    have h4 : ((v - ((shiftC β n : ℝ) : ℂ) • u : sector d L n) : L2 d L n) =
        (v : L2 d L n) + (-((shiftC β n : ℝ) : ℂ)) • (u : L2 d L n) := by
      rw [neg_smul, ← sub_eq_add_neg]; rfl
    rw [h4, A.coeff_add, A.coeff_smul, neg_mul, ← sub_eq_add_neg]
  change coeff (v : L2 d L n) K = ((homSym L β μ 0 K : ℝ) : ℂ) * coeff (u : L2 d L n) K + _ ↔ _
  rw [h2, h3, sub_eq_iff_eq_add]

/-- `K_n u = K_n^{free} u + β n(n-1)/2 u`. -/
theorem homK_box_apply (W : Interaction d R) (h1 : ∀ x, W.periodic L x = 1) (β μ : ℝ)
    {u : sector d L n} (hu : u ∈ (homK W L β μ 0 n).domain) :
    ∃ hu' : u ∈ (homK (freeInteraction d) L β μ 0 n).domain,
      homK W L β μ 0 n ⟨u, hu⟩ =
        homK (freeInteraction d) L β μ 0 n ⟨u, hu'⟩ + ((shiftC β n : ℝ) : ℂ) • u := by
  have h := (mem_graph_box W h1 β μ u _).1 ((homK W L β μ 0 n).mem_graph ⟨u, hu⟩)
  obtain ⟨⟨x, hx⟩, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1 h
  simp only at hx1 hx2
  subst hx1
  exact ⟨hx, by rw [hx2, sub_add_cancel]⟩

/-- A free eigenvector is an eigenvector of `K_n`, with the shifted eigenvalue. -/
theorem homK_box_eigen (W : Interaction d R) (h1 : ∀ x, W.periodic L x = 1) (β μ : ℝ)
    {u : sector d L n} (hu : u ∈ (homK (freeInteraction d) L β μ 0 n).domain) {r : ℝ}
    (h : homK (freeInteraction d) L β μ 0 n ⟨u, hu⟩ = (r : ℂ) • u) :
    ∃ hu' : u ∈ (homK W L β μ 0 n).domain,
      homK W L β μ 0 n ⟨u, hu'⟩ = ((r + shiftC β n : ℝ) : ℂ) • u := by
  have h2 : (u, ((r + shiftC β n : ℝ) : ℂ) • u) ∈ (homK W L β μ 0 n).graph := by
    rw [mem_graph_box W h1, Complex.ofReal_add, add_smul, add_sub_cancel_right, ← h]
    exact (homK (freeInteraction d) L β μ 0 n).mem_graph ⟨u, hu⟩
  obtain ⟨⟨x, hx⟩, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1 h2
  simp only at hx1 hx2
  subst hx1
  exact ⟨hx, hx2⟩

/-- `e^{-K_n} = e^{-β n(n-1)/2} e^{-K_n^{free}}`, and the trace only decreases. -/
theorem box_negExp (W : Interaction d R) (h1 : ∀ x, W.periodic L x = 1) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    (n : ℕ) {Bf : sector d L n →L[ℂ] sector d L n}
    (hBf : IsNegExp _ (isSelfAdjoint_localK hβ (freeInteraction d) (constM L β μ 0) n) Bf) :
    let B := ((Real.exp (-shiftC β n) : ℝ) : ℂ) • Bf
    IsNegExp _ (isSelfAdjoint_homK W L hβ μ 0 n) B ∧ B.IsPositive ∧
      B.positiveTrace ≤ Bf.positiveTrace := by
  intro B
  obtain ⟨c, hc⟩ := I.exists_lower hβ (freeInteraction d) (constM L β μ 0) n
  have hfree : homK (freeInteraction d) L β μ 0 n = localK (freeInteraction d) (constM L β μ 0) n :=
    homK_eq_localK hβ μ 0 n
  -- the lower bound of `K_n`
  have hc' : ∀ x : (homK W L β μ 0 n).domain, (c + shiftC β n) * ‖(x : sector d L n)‖ ^ 2 ≤
      RCLike.re ⟪homK W L β μ 0 n x, (x : sector d L n)⟫_ℂ := by
    rintro ⟨u, hu⟩
    obtain ⟨hu', h⟩ := homK_box_apply W h1 β μ hu
    have hg : (u, homK (freeInteraction d) L β μ 0 n ⟨u, hu'⟩) ∈
        (localK (freeInteraction d) (constM L β μ 0) n).graph := by
      rw [← hfree]; exact (homK (freeInteraction d) L β μ 0 n).mem_graph ⟨u, hu'⟩
    obtain ⟨⟨x, hx⟩, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1 hg
    simp only at hx1 hx2
    subst hx1
    have h2 := hc ⟨x, hx⟩
    rw [hx2] at h2
    have h3 : RCLike.re ⟪((shiftC β n : ℝ) : ℂ) • x, x⟫_ℂ = shiftC β n * ‖x‖ ^ 2 := by
      rw [inner_smul_left (𝕜 := ℂ) x x, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
        ← Complex.ofRealAm_coe]
      change (((shiftC β n : ℝ) : ℂ) * ((‖x‖ : ℝ) : ℂ) ^ 2).re = _
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    change _ ≤ RCLike.re ⟪homK W L β μ 0 n ⟨x, hu⟩, x⟫_ℂ
    rw [h, inner_add_left, map_add, h3, add_mul]
    exact add_le_add h2 le_rfl
  obtain ⟨κ, b, lam, hb⟩ := I.exists_eigenbasis hβ (freeInteraction d) (constM L β μ 0) n
  have hbf : ∀ k, ∃ hk : b k ∈ (homK (freeInteraction d) L β μ 0 n).domain,
      homK (freeInteraction d) L β μ 0 n ⟨b k, hk⟩ = (lam k : ℂ) • b k := by
    intro k
    rw [hfree]; exact hb k
  obtain ⟨B', hB'⟩ := C.exists_isNegExp (isSelfAdjoint_homK W L hβ μ 0 n) hc'
  have hb' : ∀ k, ∃ hk : b k ∈ (homK W L β μ 0 n).domain,
      homK W L β μ 0 n ⟨b k, hk⟩ = ((lam k + shiftC β n : ℝ) : ℂ) • b k := by
    intro k
    obtain ⟨hk, h⟩ := hbf k
    exact homK_box_eigen W h1 β μ hk h
  have hBB : B' = B := by
    refine I.clm_ext_basis b fun k => ?_
    obtain ⟨hk, h⟩ := hb' k
    obtain ⟨hk2, h2⟩ := hb k
    change B' (b k) = ((Real.exp (-shiftC β n) : ℝ) : ℂ) • Bf (b k)
    rw [C.isNegExp_apply_eigenvector _ hc' hB' hk h, C.isNegExp_apply_eigenvector _ hc hBf hk2 h2,
      smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3; ring
  have hN : IsNegExp _ (isSelfAdjoint_homK W L hβ μ 0 n) B := hBB ▸ hB'
  refine ⟨hN, C.isPositive_of_isNegExp _ hc' hN, ?_⟩
  rw [C.positiveTrace_isNegExp _ hc' hN b (fun k => lam k + shiftC β n) hb',
    C.positiveTrace_isNegExp _ hc hBf b lam hb]
  refine _root_.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have : 0 ≤ shiftC β n := mul_nonneg hβ.le (Nat.cast_nonneg _)
  linarith

/-- The grand-canonical Gibbs state of the box potential exists. -/
theorem box_exists (W : Interaction 1 R) (h1 : ∀ x, W.periodic L x = 1) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    ∃ Γ, IsGrandCanonical (homK W L β μ 0) (isSelfAdjoint_homK W L hβ μ 0) Γ := by
  choose Bf hBf hpos _ using fun n => NYMomentum.trace_localK (L := L) le_rfl hβ
    (freeInteraction 1) (constM L β μ 0) n
  have h := fun n => box_negExp W h1 hβ μ n (hBf n)
  have hZf := I.partition_lt_top hβ (freeInteraction 1) (fun _ => le_rfl) (constM L β μ 0) hBf
  refine I.exists_isGrandCanonical (isSelfAdjoint_homK W L hβ μ 0) (fun n => (h n).1)
    (fun n => (h n).2.1) ?_ fun h0 => ?_
  · exact ((_root_.tsum_le_tsum fun n => (h n).2.2).trans_lt hZf).ne
  · have h2 := tsum_eq_zero_iff.1 h0 0
    have e : ((Real.exp (-shiftC β 0) : ℝ) : ℂ) • Bf 0 = Bf 0 := by simp [shiftC]
    rw [e] at h2
    exact (hpos 0).ne' h2

end NYMomentum.N

end
