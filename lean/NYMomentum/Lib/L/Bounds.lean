module

public import NYMomentum.Lib.L.Entropy
public import NYMomentum.Lib.L.Lower

/-!
# Existence and uniform bounds of the Gibbs states (tex 1995-2068)

(e:bounds) with `b = C + 1` bounds the particle number, the kinetic energy and `⟨q⟩` above. With `b` so
small that the ideal-gas term is at most half the lower bound of `log Z`, it bounds the particle number
below.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.L

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- The trace of `e^{-K_n}` in the eigenbasis of a state. -/
theorem EigenState.trace_eq (hβ : 0 < βs) {W : Interaction d R} {m : Multipliers d L βs}
    {S : Set ℕ} {Γ : DensityMatrix d L} (E : EigenState (localK W m) S Γ) (n : ℕ)
    {B : sector d L n →L[ℂ] sector d L n} (hB : IsNegExp _ (isSelfAdjoint_localK hβ W m n) B) :
    B.positiveTrace = ∑' k, ENNReal.ofReal (Real.exp (-E.lam ⟨n, k⟩)) := by
  obtain ⟨c, hc⟩ := I.exists_lower hβ W m n
  refine C.positiveTrace_isNegExp _ hc hB (E.b n) (fun k => E.lam ⟨n, k⟩) fun k => ?_
  obtain ⟨u, hu, h⟩ := (LinearPMap.mem_graph_iff _).1 (E.eig ⟨n, k⟩)
  have hu' : (u : sector d L n) = E.b n k := hu
  have h' : localK W m n u = (E.lam ⟨n, k⟩ : ℂ) • E.b n k := h
  exact ⟨hu' ▸ u.2, by rw [← h']; congr 1; exact Subtype.ext hu'.symm⟩

/-- `Z = ∑_i e^{-λ_i}` in the grand-canonical ensemble. -/
theorem EigenState.ofReal_Z {A : SectorOps d L} {Γ : DensityMatrix d L}
    (E : EigenState A Set.univ Γ) :
    ENNReal.ofReal E.Z = ∑' i, ENNReal.ofReal (Real.exp (-E.lam i)) := by
  have h : HasSum (fun i => Real.exp (-E.lam i)) E.Z := by
    have h1 := E.hasSum_p.mul_left E.Z
    rw [mul_one] at h1
    refine h1.congr_fun fun i => ?_
    rw [E.p_of_mem i trivial, mul_div_cancel₀ _ E.Z_pos.ne']
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => (Real.exp_pos _).le) h.summable]

/-- `Z = ∑_k e^{-λ_k}` over the `N`-particle sector in the canonical ensemble. -/
theorem EigenState.ofReal_Z_canonical {A : SectorOps d L} {N : ℕ} {Γ : DensityMatrix d L}
    (E : EigenState A {N} Γ) :
    ENNReal.ofReal E.Z = ∑' k, ENNReal.ofReal (Real.exp (-E.lam ⟨N, k⟩)) := by
  have h : HasSum (fun k => Real.exp (-E.lam ⟨N, k⟩)) E.Z := by
    have h1 := E.hasSum_p.mul_left E.Z
    rw [mul_one, ← (sigma_mk_injective (i := N)).hasSum_iff (fun i hi => ?_)] at h1
    · refine h1.congr_fun fun k => ?_
      rw [Function.comp_apply, E.p_of_mem ⟨N, k⟩ rfl, mul_div_cancel₀ _ E.Z_pos.ne']
    · obtain ⟨n, k⟩ := i
      rw [E.p_of_notMem, mul_zero]
      intro h
      have h' : n = N := h
      subst h'
      exact hi ⟨k, rfl⟩
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => (Real.exp_pos _).le) h.summable]

theorem exists_log_Z_lower (hd : 1 ≤ d) (W : Interaction d R) (hβ : 0 < βs) (C₀ : ℝ) :
    ∃ c > 0, ∃ L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], L₀ ≤ L → ∀ m : Multipliers d L βs, BddBy m C₀ →
      ∀ (Γ : DensityMatrix d L) (E : EigenState (localK W m) Set.univ Γ),
        c * L ^ d ≤ Real.log E.Z := by
  obtain ⟨c, hc, L₀, h⟩ := exists_partition_lower hd W hβ C₀
  refine ⟨c, hc, L₀, fun L _ hL m hm Γ E => ?_⟩
  choose B hB _ _ using fun n => trace_localK (L := L) hd hβ W m n
  have h1 := h L hL m hm B hB
  simp only [fun n => E.trace_eq hβ n (hB n)] at h1
  rw [← tsum_sigma fun (n : ℕ) (k : E.κ n) => ENNReal.ofReal (Real.exp (-E.lam ⟨n, k⟩)),
    ← E.ofReal_Z, ENNReal.ofReal_le_ofReal_iff E.Z_pos.le] at h1
  exact (Real.le_log_iff_exp_le E.Z_pos).2 h1

theorem exists_canonical_log_Z_lower (hd : 1 ≤ d) (W : Interaction d R) (hβ : 0 < βs) (C₀ ρ₁ : ℝ) :
    ∃ C L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], L₀ ≤ L → ∀ m : Multipliers d L βs, BddBy m C₀ →
      ∀ N : ℕ, (N : ℝ) ≤ ρ₁ * L ^ d → ∀ (Γ : DensityMatrix d L) (E : EigenState (localK W m) {N} Γ),
        -(C * L ^ d) ≤ Real.log E.Z := by
  obtain ⟨C, L₀, h⟩ := exists_canonical_partition_lower hd W hβ C₀ ρ₁
  refine ⟨C, L₀, fun L _ hL m hm N hN Γ E => ?_⟩
  obtain ⟨B, hB, -, -⟩ := trace_localK (L := L) hd hβ W m N
  have h1 := h L hL m hm N hN B hB
  rw [E.trace_eq hβ N hB, ← E.ofReal_Z_canonical, ENNReal.ofReal_le_ofReal_iff E.Z_pos.le] at h1
  exact (Real.le_log_iff_exp_le E.Z_pos).2 h1

/-- Existence of the grand-canonical state from coercivity, for every `L`. -/
theorem exists_localGibbs_of_coercive (hd : 1 ≤ d) (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) {c₁ C : ℝ} (hc₁ : 0 < c₁) {q : ∀ n, sector d L n → ℝ}
    (hq : ∀ n ψ, 0 ≤ q n ψ) (hK : Coercive W m c₁ C q) :
    ∃ Γ : DensityMatrix d L, IsLocalGibbs hβ W m Γ := by
  choose B hB hpos hfin using fun n => trace_localK (L := L) hd hβ W m n
  obtain ⟨κ, b, lam, hgr, hb⟩ := exists_eigenbases hβ W m
  have hgr' (n : ℕ) (k : κ n) := hgr ⟨n, k⟩
  simp only [graph_localK hβ] at hgr'
  have hlam (i : Σ n, κ n) : c₁ * kin (b i.1 i.2 : L2 d L i.1) - C * i.1 ≤ lam i := by
    obtain ⟨D, hD, h⟩ := hgr' i.1 i.2
    have h1 := hK i.1 (b i.1 i.2) D hD
    have h2 : (localForm W m (b i.1 i.2 : L2 d L i.1) (b i.1 i.2 : L2 d L i.1) D D).re = lam i := by
      rw [show localForm W m (b i.1 i.2 : L2 d L i.1) (b i.1 i.2 : L2 d L i.1) D D =
        ⟪b i.1 i.2, (lam i : ℂ) • b i.1 i.2⟫_ℂ from h _ D hD, sec_inner_smul_right,
        Complex.re_ofReal_mul, sec_re_inner_self, (b i.1).orthonormal.1]
      simp
    rw [h2, (b i.1).orthonormal.1, one_pow, mul_one] at h1
    linarith [hq i.1 (b i.1 i.2)]
  refine I.exists_isGrandCanonical (isSelfAdjoint_localK hβ W m) hB (fun n => ?_) (ne_of_lt ?_)
    fun h => (hpos 0).ne' (tsum_eq_zero_iff.1 h 0)
  · obtain ⟨c, hc⟩ := I.exists_lower hβ W m n
    exact NYMomentum.C.isPositive_of_isNegExp _ hc (hB n)
  · simp only [fun n => (hb n (B n) (hB n)).2]
    rw [← tsum_sigma fun (n : ℕ) (k : κ n) => ENNReal.ofReal (Real.exp (-lam ⟨n, k⟩))]
    refine (_root_.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans_lt
      (ideal_sum_lt_top hc₁ C b fun n k => (hgr' n k).imp fun D hD => hD.1)
    linarith [hlam i]

/-- The state on one sector. -/
theorem exists_isCanonical (hd : 1 ≤ d) (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) (N : ℕ) :
    ∃ Γ : DensityMatrix d L, IsCanonical (localK W m) (isSelfAdjoint_localK hβ W m) N Γ := by
  classical
  obtain ⟨B, hB, hpos, hfin⟩ := trace_localK (L := L) hd hβ W m N
  obtain ⟨c, hc⟩ := I.exists_lower hβ W m N
  have hBp := C.isPositive_of_isNegExp _ hc hB
  obtain ⟨κ, b, lam, hgr, hb⟩ := exists_eigenbases hβ W m
  obtain ⟨e, he⟩ := exists_fockBasis_of b
  set V := lp.singleContinuousLinearMap ℂ (fun n => sector d L n) 2 N with hV
  have hVa (φ : sector d L N) : V φ = (lp.single 2 N φ : Fock d L) := rfl
  have hVs (Ψ : Fock d L) : V.adjoint Ψ = Ψ N := by
    refine ext_inner_left ℂ fun φ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hVa, inner_single]
  set T : Fock d L →L[ℂ] Fock d L := V ∘L B ∘L V.adjoint with hT
  have hTa (Ψ : Fock d L) : T Ψ = (lp.single 2 N (B (Ψ N)) : Fock d L) := by
    rw [hT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hVs, hVa]
  have hTp : T.IsPositive := hBp.conj_adjoint V
  have hTtr : T.positiveTrace = B.positiveTrace := by
    rw [hTp.positiveTrace_eq_tsum e, hBp.positiveTrace_eq_tsum (b N),
      ← (sigma_mk_injective (i := N)).tsum_eq]
    · refine tsum_congr fun k => ?_
      rw [hTa, he, lp.single_apply_self, inner_single, lp.single_apply_self]
    · intro i hi
      by_contra h
      refine hi ?_
      have h1 : N ≠ i.1 := by
        obtain ⟨n, k⟩ := i
        rintro rfl
        exact h ⟨k, rfl⟩
      beta_reduce
      rw [hTa, he, lp.single_apply_ne _ _ _ h1, map_zero, lp.single_zero, inner_zero_right]
      simp
  have hZ : B.positiveTrace ≠ ∞ := hfin.ne
  have hZr : 0 < B.positiveTrace.toReal := ENNReal.toReal_pos hpos.ne' hZ
  refine ⟨⟨((B.positiveTrace.toReal⁻¹ : ℝ) : ℂ) • T, ?_, ?_⟩, B, hB, hZ, fun Ψ => ⟨?_, fun n hn => ?_⟩⟩
  · exact hTp.smul_of_nonneg (by exact_mod_cast (inv_pos.2 hZr).le)
  · have h1 := ContinuousLinearMap.positiveTrace_smul (𝕜 := ℂ) (B.positiveTrace⁻¹).toNNReal T
    have h2 : (((B.positiveTrace⁻¹).toNNReal : ℝ)) = B.positiveTrace.toReal⁻¹ := by
      rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_inv]
    rw [h2, hTtr, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 hpos.ne'),
      ENNReal.inv_mul_cancel hpos.ne' hZ] at h1
    exact h1
  · change (((B.positiveTrace.toReal⁻¹ : ℝ) : ℂ) • T Ψ) N = _
    rw [FunLike.coe_smul, Pi.smul_apply, hTa, lp.single_apply_self]
  · change (((B.positiveTrace.toReal⁻¹ : ℝ) : ℂ) • T Ψ) n = _
    rw [FunLike.coe_smul, Pi.smul_apply, hTa, lp.single_apply_ne _ _ _ hn, smul_zero]

/-- Densities as real sums. -/
theorem EigenState.density_real (hβ : 0 < βs) {W : Interaction d R} {m : Multipliers d L βs}
    {S : Set ℕ} {Γ : DensityMatrix d L} (E : EigenState (localK W m) S Γ)
    (hN : Summable fun i => E.p i * i.1)
    (hT : Summable fun i => E.p i * kin (E.vec i : L2 d L i.1)) :
    Γ.density = ENNReal.ofReal ((∑' i, E.p i * i.1) / L ^ d) ∧
    Γ.kineticDensity = ENNReal.ofReal ((∑' i, E.p i * kin (E.vec i : L2 d L i.1)) / L ^ d) := by
  have hL : 0 < L ^ d := pow_pos Fact.out d
  have h1 := E.density_eq
  have h2 := E.kineticDensity_eq (E.exists_isMomentum hβ)
  have hLt : ENNReal.ofReal (L ^ d) ≠ ∞ := ENNReal.ofReal_ne_top
  have hL0 : ENNReal.ofReal (L ^ d) ≠ 0 := (ENNReal.ofReal_pos.2 hL).ne'
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (E.p_nonneg i) (Nat.cast_nonneg _)) hN] at h1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (E.p_nonneg i) (kin_nonneg _)) hT] at h2
  rw [ENNReal.ofReal_div_of_pos hL, ENNReal.ofReal_div_of_pos hL]
  exact ⟨(ENNReal.eq_div_iff hL0 hLt).2 h1, (ENNReal.eq_div_iff hL0 hLt).2 h2⟩

/-- The bounds (e:locbounds) at the initial time and `⟨q⟩ ≤ C'V`. The constants depend only on `W`, `d`,
`β_*`, the bound `C₀` of the multipliers and the constants `c₁`, `C` of the coercivity. -/
theorem localGibbs_bounds (hd : 1 ≤ d) (W : Interaction d R) (hβ : 0 < βs) (C₀ : ℝ) {c₁ : ℝ}
    (hc₁ : 0 < c₁) (C : ℝ) :
    ∃ c > 0, ∃ C' L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], L₀ ≤ L → ∀ m : Multipliers d L βs, BddBy m C₀ →
      ∀ q : ∀ n, sector d L n → ℝ, (∀ n ψ, 0 ≤ q n ψ) → Coercive W m c₁ C q →
      ∀ Γ : DensityMatrix d L, IsLocalGibbs hβ W m Γ →
        ENNReal.ofReal c ≤ Γ.density ∧ Γ.density ≤ ENNReal.ofReal C' ∧
        Γ.kineticDensity ≤ ENNReal.ofReal C' ∧
        ∀ E : EigenState (localK W m) Set.univ Γ,
          (Summable fun i => E.p i * q i.1 (E.vec i)) ∧
          ∑' i, E.p i * q i.1 (E.vec i) ≤ C' * L ^ d := by
  obtain ⟨c, hc, L₀, hlow⟩ := exists_log_Z_lower hd W hβ C₀
  have hI : 0 < idealC d (c₁ / 2) := idealC_pos (half_pos hc₁)
  set I₀ := idealC d (c₁ / 2)
  set A := I₀ * Real.exp (C + 1) with hA
  have hA0 : 0 < A := by positivity
  set b := Real.log (c / (2 * I₀)) with hb
  have hbI : I₀ * Real.exp b = c / 2 := by
    rw [hb, Real.exp_log (by positivity)]; field_simp
  refine ⟨c / (2 * (|b - C| + 1)), by positivity, A + 2 * A / c₁, max 1 L₀,
    fun L _ hL m hm q hq hK Γ hΓ => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hV : 0 < L ^ d := by positivity
  have key (E : EigenState (localK W m) Set.univ Γ) :
      (Summable fun i => E.p i * i.1) ∧ (Summable fun i => E.p i * kin (E.vec i : L2 d L i.1)) ∧
      (Summable fun i => E.p i * q i.1 (E.vec i)) ∧
      c / (2 * (|b - C| + 1)) * L ^ d ≤ ∑' i, E.p i * i.1 ∧ ∑' i, E.p i * i.1 ≤ A * L ^ d ∧
      ∑' i, E.p i * kin (E.vec i : L2 d L i.1) ≤ 2 * A / c₁ * L ^ d ∧
      ∑' i, E.p i * q i.1 (E.vec i) ≤ A * L ^ d := by
    obtain ⟨hN, hT, hQ, -, hent⟩ := E.entropy_bound hβ hL1 hc₁ hq hK
    have h0 := hlow L ((le_max_right _ _).trans hL) m hm Γ E
    have n1 : 0 ≤ ∑' i, E.p i * (i.1 : ℝ) :=
      tsum_nonneg fun i => mul_nonneg (E.p_nonneg i) (Nat.cast_nonneg _)
    have n2 : 0 ≤ ∑' i, E.p i * kin (E.vec i : L2 d L i.1) :=
      tsum_nonneg fun i => mul_nonneg (E.p_nonneg i) (kin_nonneg _)
    have n3 : 0 ≤ ∑' i, E.p i * q i.1 (E.vec i) :=
      tsum_nonneg fun i => mul_nonneg (E.p_nonneg i) (hq _ _)
    have h1 := hent (C + 1)
    have h2 := hent b
    rw [hbI] at h2
    rw [← hA, add_sub_cancel_left, one_mul] at h1
    have hcV : 0 < c * L ^ d := by positivity
    have n4 := mul_nonneg (half_pos hc₁).le n2
    refine ⟨hN, hT, hQ, ?_, by linarith, ?_, by linarith⟩
    · have h3 : -(b - C) * ∑' i, E.p i * (i.1 : ℝ) ≤ |b - C| * ∑' i, E.p i * (i.1 : ℝ) :=
        mul_le_mul_of_nonneg_right (neg_le_abs _) n1
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
      linarith
  obtain ⟨E⟩ := exists_eigenState hβ W m hΓ
  obtain ⟨hN, hT, -, k1, k2, k3, -⟩ := key E
  obtain ⟨e1, e2⟩ := E.density_real hβ hN hT
  have hA1 : 0 < 2 * A / c₁ := by positivity
  refine ⟨?_, ?_, ?_, fun E => ⟨(key E).2.2.1, (key E).2.2.2.2.2.2.trans ?_⟩⟩
  · rw [e1]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hV).2 k1)
  · rw [e1]
    exact ENNReal.ofReal_le_ofReal (((div_le_iff₀ hV).2 k2).trans (by linarith))
  · rw [e2]
    exact ENNReal.ofReal_le_ofReal (((div_le_iff₀ hV).2 k3).trans (by linarith))
  · exact mul_le_mul_of_nonneg_right (by linarith) hV.le

theorem canonical_bounds (hd : 1 ≤ d) (W : Interaction d R) (hβ : 0 < βs) (C₀ : ℝ) {c₁ : ℝ}
    (hc₁ : 0 < c₁) (C ρ₁ : ℝ) :
    ∃ C' L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], L₀ ≤ L → ∀ m : Multipliers d L βs, BddBy m C₀ →
      Coercive W m c₁ C (fun _ _ => 0) → ∀ N : ℕ, (N : ℝ) ≤ ρ₁ * L ^ d → ∀ Γ : DensityMatrix d L,
        IsCanonical (localK W m) (isSelfAdjoint_localK hβ W m) N Γ →
          Γ.density = ENNReal.ofReal (N / L ^ d) ∧ Γ.kineticDensity ≤ ENNReal.ofReal C' := by
  obtain ⟨C₁, L₀, hlow⟩ := exists_canonical_log_Z_lower hd W hβ C₀ ρ₁
  refine ⟨2 * (idealC d (c₁ / 2) * Real.exp C + C₁) / c₁, max 1 L₀,
    fun L _ hL m hm hK N hN' Γ hΓ => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hV : 0 < L ^ d := by positivity
  obtain ⟨E⟩ := exists_eigenState_canonical hβ W m hΓ
  obtain ⟨hN, hT, -, -, hent⟩ := E.entropy_bound hβ hL1 hc₁ (fun _ _ => le_rfl) hK
  obtain ⟨e1, e2⟩ := E.density_real hβ hN hT
  have h0 := hlow L ((le_max_right _ _).trans hL) m hm N hN' Γ E
  have h1 := hent C
  simp only [mul_zero, tsum_zero, sub_self, zero_mul, add_zero] at h1
  refine ⟨?_, ?_⟩
  · rw [e1]
    congr 2
    have h2 : ∀ i : E.Idx, E.p i * (i.1 : ℝ) = E.p i * N := fun i => by
      by_cases h : i.1 ∈ ({N} : Set ℕ)
      · rw [Set.mem_singleton_iff.1 h]
      · rw [E.p_of_notMem i h, zero_mul, zero_mul]
    simp only [h2]
    rw [tsum_mul_right, E.hasSum_p.tsum_eq, one_mul]
  · rw [e2]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hV).2 ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
    linarith

end NYMomentum.L

end
