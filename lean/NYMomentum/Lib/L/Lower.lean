module

public import NYMomentum.Lib.L.Count
public import NYMomentum.Lib.L.Peierls

/-!
# Lower bounds of the partition functions (tex 1998-2040)

Peierls' inequality with the Slater vectors of the packets. Grand canonical: all subsets of the grid give
`∑_S e^{-C|S|} = (1 + e^{-C})^{#grid}`. Canonical: one Slater vector suffices.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.L

open B

variable {d : ℕ} {R βs : ℝ}

/-- `W` is bounded. -/
theorem exists_interaction_bound (W : Interaction d R) : ∃ MW : ℝ, ∀ x, |W.toFun x| ≤ MW := by
  have hs : HasCompactSupport W.toFun :=
    (isCompact_closedBall (0 : Space d) R).of_isClosed_subset (isClosed_tsupport _) W.support'
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous W.continuous'
  exact ⟨C, hC⟩

/-- Orthonormal vectors `ψ_S`, indexed by the subsets `S` of a grid of `M^d` points with `ℓ M ≤ L`, of
energy at most `C |S|`, with `C` independent of `L`, `M` and the multipliers. -/
theorem exists_packet_family (hd : 1 ≤ d) (W : Interaction d R) (C₀ : ℝ) {l : ℝ} (hl : 0 < l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) [Fact (0 < L)], l ≤ L → 2 * R < L → ∀ M : ℕ, l * M ≤ L →
      ∀ m : Multipliers d L βs, BddBy m C₀ →
      ∃ (N : Finset (Fin d → Fin M) → ℕ) (ψ : ∀ S, sector d L (N S))
        (D : ∀ S, Fin (N S) → Fin d → L2 d L (N S)), (∀ S, N S = S.card) ∧
        Orthonormal ℂ (fun S => (lp.single 2 (N S) (ψ S) : Fock d L)) ∧
        (∀ S, IsMomentum (ψ S : L2 d L (N S)) (D S)) ∧
        ∀ S, (localForm W m (ψ S : L2 d L (N S)) (ψ S : L2 d L (N S)) (D S) (D S)).re ≤ C * N S := by
  obtain ⟨T, hT, hpack⟩ := exists_packets d hl
  obtain ⟨MW, hMW⟩ := exists_interaction_bound W
  have hMW0 : 0 ≤ MW := (abs_nonneg _).trans (hMW 0)
  have hK := mul_nonneg (mul_nonneg (abs_nonneg C₀) hMW0) (nbr_nonneg (d := d) (R := R) hl)
  refine ⟨|C₀| * (T + d + 1) + |C₀| * MW * nbr d R l, by positivity, fun L _ hL hR M hM m hm => ?_⟩
  obtain ⟨g, hg, hsupp, hkin⟩ := hpack L M hL hM
  obtain ⟨v₀, hv₀⟩ := C.exists_sector_ne_zero hd L 0
  set v : sector d L 0 := ((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀ with hvdef
  have hv : ‖v‖ = 1 := by
    rw [hvdef, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
  choose D hD hDk using fun S : Finset (Fin d → Fin M) =>
    slater_kinetic hg hv hT hkin S.nodup_toList
  refine ⟨fun S => S.toList.length, fun S => slater g v S.toList, D, fun S => S.length_toList,
    orthonormal_slaterF hg hv, hD, fun S => ?_⟩
  have h1 : ‖(slater g v S.toList : L2 d L S.toList.length)‖ = 1 := by
    have h := norm_slaterF (v := v) hg hv S.nodup_toList
    rwa [slaterF, lp.norm_single (by simp)] at h
  refine form_upper W m hm h1 (hDk S) ?_
  filter_upwards [slater_support v hsupp S.nodup_toList,
    ae_all_iff.2 fun j => C.symB_bound (n := S.toList.length) m hm j] with X h2 h3 h4
  obtain ⟨c, hc1, -, hc3⟩ := h2 h4
  exact symV_le W hMW hR hl hL (grid_disjoint hl hM) m h3 c hc1 hc3

theorem exists_partition_lower (hd : 1 ≤ d) (W : Interaction d R) (hβ : 0 < βs) (C₀ : ℝ) :
    ∃ c > 0, ∃ L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], L₀ ≤ L → ∀ m : Multipliers d L βs, BddBy m C₀ →
      ∀ B : ∀ n, sector d L n →L[ℂ] sector d L n,
        (∀ n, IsNegExp _ (isSelfAdjoint_localK hβ W m n) (B n)) →
        ENNReal.ofReal (Real.exp (c * L ^ d)) ≤ ∑' n, (B n).positiveTrace := by
  obtain ⟨C, hC, h⟩ := exists_packet_family (βs := βs) hd W C₀ one_pos
  have hlog : 0 < Real.log (1 + Real.exp (-C)) := Real.log_pos (by linarith [Real.exp_pos (-C)])
  refine ⟨Real.log (1 + Real.exp (-C)) / 2 ^ d, by positivity, max 2 (2 * R + 1),
    fun L _ hL m hm B hB => ?_⟩
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hLR : 2 * R < L := by linarith [(le_max_right 2 (2 * R + 1)).trans hL]
  have hM : (1 : ℝ) * ⌊L⌋₊ ≤ L := by rw [one_mul]; exact Nat.floor_le (by linarith)
  obtain ⟨N, ψ, D, hN, ho, hD, hE⟩ := h L (by linarith) hLR ⌊L⌋₊ hM m hm
  obtain ⟨κ, b, lam, hgr, hb⟩ := exists_eigenbases hβ W m
  have hP := peierls hβ W m b lam hgr N ψ ho D hD
  rw [tsum_sigma fun (n : ℕ) (k : κ n) => ENNReal.ofReal (Real.exp (-lam ⟨n, k⟩))] at hP
  simp only [fun n => (hb n (B n) (hB n)).2]
  refine le_trans ?_ hP
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∑ S : Finset (Fin d → Fin ⌊L⌋₊), Real.exp (-C) ^ S.card =
      (1 + Real.exp (-C)) ^ (⌊L⌋₊ ^ d) := by
    have := Fintype.sum_pow_mul_eq_add_pow (Fin d → Fin ⌊L⌋₊) (Real.exp (-C)) 1
    simp only [one_pow, mul_one, Fintype.card_fun, Fintype.card_fin] at this
    rw [this, add_comm]
  have h2 : (L / 2) ^ d ≤ (⌊L⌋₊ : ℝ) ^ d := by
    refine pow_le_pow_left₀ (by linarith) ?_ d
    linarith [Nat.lt_floor_add_one L]
  calc Real.exp (Real.log (1 + Real.exp (-C)) / 2 ^ d * L ^ d)
      = Real.exp (Real.log (1 + Real.exp (-C)) * (L / 2) ^ d) := by rw [div_pow]; congr 1; ring
    _ ≤ Real.exp (Real.log (1 + Real.exp (-C)) * ((⌊L⌋₊ ^ d : ℕ) : ℝ)) := by
        rw [Nat.cast_pow]; gcongr
    _ = (1 + Real.exp (-C)) ^ (⌊L⌋₊ ^ d) := by
        rw [mul_comm, Real.exp_natCast_mul, Real.exp_log (by positivity)]
    _ = _ := h1.symm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        have := hE S
        rw [show (N S : ℝ) = S.card by rw [hN]] at this
        linarith

theorem exists_canonical_partition_lower (hd : 1 ≤ d) (W : Interaction d R) (hβ : 0 < βs)
    (C₀ ρ₁ : ℝ) :
    ∃ C L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], L₀ ≤ L → ∀ m : Multipliers d L βs, BddBy m C₀ →
      ∀ N : ℕ, (N : ℝ) ≤ ρ₁ * L ^ d → ∀ B : sector d L N →L[ℂ] sector d L N,
        IsNegExp _ (isSelfAdjoint_localK hβ W m N) B →
        ENNReal.ofReal (Real.exp (-(C * L ^ d))) ≤ B.positiveTrace := by
  set r : ℝ := max 1 ρ₁ with hr
  have hr1 : 1 ≤ r := le_max_left _ _
  have hl : 0 < 1 / (2 * r) := by positivity
  obtain ⟨C, hC, h⟩ := exists_packet_family (βs := βs) hd W C₀ hl
  refine ⟨C * ρ₁, max 1 (2 * R + 1), fun L _ hL m hm N hN B hB => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLR : 2 * R < L := by linarith [(le_max_right 1 (2 * R + 1)).trans hL]
  have hl1 : 1 / (2 * r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  set M : ℕ := ⌊2 * r * L⌋₊ with hMdef
  have hM : 1 / (2 * r) * M ≤ L := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm L]
    exact Nat.floor_le (by positivity)
  have hrL : 1 ≤ r * L := by nlinarith
  have hMr : r * L ≤ M := by
    have := Nat.lt_floor_add_one (2 * r * L)
    rw [← hMdef] at this
    linarith
  obtain ⟨N', ψ, D, hN', ho, hD, hE⟩ := h L (hl1.trans hL1) hLR M hM m hm
  have hcard : N ≤ (Finset.univ : Finset (Fin d → Fin M)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : (N : ℝ) ≤ (M : ℝ) ^ d := by
      refine hN.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) hMr d))
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (le_max_right 1 ρ₁).trans (le_self_pow₀ hr1 (by lia))
    exact_mod_cast h1
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hcard
  have hNS : N' S = N := (hN' S).trans hS
  subst hNS
  obtain ⟨κ, b, lam, hgr, hb⟩ := exists_eigenbases hβ W m
  rw [(hb _ B hB).2]
  have hψ : ‖ψ S‖ = 1 := by
    have := ho.1 S
    rwa [lp.norm_single (by simp)] at this
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    ((exp_neg_form_le hβ W m (b (N' S)) (fun k => lam ⟨N' S, k⟩) (fun k => hgr ⟨N' S, k⟩) (ψ S) hψ
      (hD S)).trans (_root_.tsum_le_tsum fun k => ?_))
  · have h1 := hE S
    have h2 := mul_le_mul_of_nonneg_left hN hC
    rw [mul_assoc]
    linarith
  · refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)
    have h3 := norm_inner_le_norm (𝕜 := ℂ) (b (N' S) k) (ψ S)
    rw [(b (N' S)).orthonormal.1 k, hψ, mul_one] at h3
    exact pow_le_one₀ (norm_nonneg _) h3

end NYMomentum.L

end
