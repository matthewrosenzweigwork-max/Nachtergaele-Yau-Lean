module

public import NYMomentum.Lib.G.TimeAverage
public import NYMomentum.Lib.H.Pure
public import NYMomentum.Lib.H.Cutoff
public import NYMomentum.Lib.A.SectorPerm
public import NYMomentum.Lib.A.EnergyOperator

/-!
# Approximation of the potential term

(tex 1118-1147) With `D_M = P_M ψ_t` and `F_M = (i/h) P_M (ψ_{t+h} - ψ_t) - T D_M`, the Fourier
coefficients of `F_M - V D_M` are bounded by `(2e/|h| + C |h| (1 + M²)) C (1 + |P|²)` if both
`‖Q_M ψ_t‖` and `‖Q_M ψ_{t+h}‖` are at most `e`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.H

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : E →ₗ.[ℂ] E}

/-- `‖e^{-isA} φ - φ‖ ≤ |s| ‖A φ‖`. -/
theorem norm_flow_sub_le (hA : IsSelfAdjoint A) (φ : A.domain) (s : ℝ) :
    ‖G.flow hA s (φ : E) - φ‖ ≤ ‖A φ‖ * |s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.univ) (C := ‖A φ‖)
    (f := fun s : ℝ => G.flow hA (-s) (φ : E)) (x := 0) (y := -s)
    (fun x _ => (G.hasDerivAt_flow_neg hA φ x).hasDerivWithinAt)
    (fun x _ => by rw [G.norm_flow, norm_smul, Complex.norm_I, one_mul]) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  simpa [G.flow_zero] using h

/-- The difference quotient tested against a vector of the domain. -/
theorem norm_inner_quotient_le (hA : IsSelfAdjoint A) (φ u : A.domain) (h : ℝ) :
    ‖⟪(φ : E), G.flow hA h (u : E) - u + (h : ℂ) • (Complex.I • A u)⟫_ℂ‖ ≤
      ‖A φ‖ * ‖A u‖ * h ^ 2 := by
  have hd (x : ℝ) : HasDerivAt (fun s : ℝ => ⟪(φ : E), G.flow hA (-s) (u : E) - u -
      (s : ℂ) • (Complex.I • A u)⟫_ℂ)
      (⟪(φ : E), G.flow hA (-x) (Complex.I • A u) - Complex.I • A u⟫_ℂ) x := by
    have h1 := (G.hasDerivAt_flow_neg hA u x).sub_const (u : E)
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) • (Complex.I • A u)) (Complex.I • A u) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).smul_const (Complex.I • A u)
    exact ((innerSL ℂ (φ : E)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (h1.sub h2)
  have hb (x : ℝ) : ‖⟪(φ : E), G.flow hA (-x) (Complex.I • A u) - Complex.I • A u⟫_ℂ‖ ≤
      ‖A φ‖ * ‖A u‖ * |x| := by
    have e : ⟪(φ : E), G.flow hA (-x) (Complex.I • A u) - Complex.I • A u⟫_ℂ =
        ⟪G.flow hA x (φ : E) - φ, Complex.I • A u⟫_ℂ := by
      rw [inner_sub_right, inner_sub_left, G.inner_flow]
    rw [e]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    calc _ ≤ ‖A φ‖ * |x| * ‖A u‖ := by gcongr; exact norm_flow_sub_le hA φ x
      _ = _ := by ring
  have hc := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.uIcc 0 (-h))
    (C := ‖A φ‖ * ‖A u‖ * |h|) (x := 0) (y := -h) (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => (hb x).trans (mul_le_mul_of_nonneg_left (by
      have := Set.abs_sub_left_of_mem_uIcc hx
      simpa using this) (by positivity))) (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  have e2 : ‖A φ‖ * ‖A u‖ * |h| * ‖-h - 0‖ = ‖A φ‖ * ‖A u‖ * h ^ 2 := by
    rw [sub_zero, norm_neg, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, sq]
  rw [e2] at hc
  refine le_trans (le_of_eq ?_) hc
  simp [G.flow_zero, sub_eq_add_neg]

end Abstract

variable {d : ℕ} {L : ℝ} {n : ℕ} {R : ℝ}

/-- The kinetic symbol. -/
@[expose] noncomputable def kin (L : ℝ) (K : Fin n → Mode d) : ℝ := ∑ j, ‖momentum L (K j)‖ ^ 2 / 2

theorem kin_nonneg (K : Fin n → Mode d) : 0 ≤ kin L K := Finset.sum_nonneg fun _ _ => by positivity

theorem kin_perm (σ : Equiv.Perm (Fin n)) (K : Fin n → Mode d) : kin L (K ∘ σ) = kin L K :=
  Equiv.sum_comp σ fun j => ‖momentum L (K j)‖ ^ 2 / 2

theorem kin_le_of_mem {M : ℝ} {K : Fin n → Mode d} (hK : K ∈ modeSet L n M) :
    kin L K ≤ n * M ^ 2 := by
  calc kin L K ≤ ∑ _j : Fin n, M ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hK j) 2
        have h2 := sq_nonneg ‖momentum L (K j)‖
        linarith
    _ = n * M ^ 2 := by simp

variable [Fact (0 < L)]

/-- The antisymmetrization of an energy pair is an energy pair. -/
theorem energyRel_antisymm {W : Interaction d R} {φ φ' : L2 d L n}
    (h : A.EnergyRel W (kin L) 1 φ φ') :
    A.EnergyRel W (kin L) 1 (A.antisymm d L n φ) (A.antisymm d L n φ') := by
  classical
  rw [A.antisymm_apply, A.antisymm_apply]
  refine A.EnergyRel.smul _ ?_
  have hs (s : Finset (Equiv.Perm (Fin n))) : A.EnergyRel W (kin L) 1
      (∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℂ) • A.permOp σ φ)
      (∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℂ) • A.permOp σ φ') := by
    induction s using Finset.induction_on with
    | empty => simpa using A.EnergyRel.zero W (kin L) 1
    | insert σ s hσ ih =>
      rw [Finset.sum_insert hσ, Finset.sum_insert hσ]
      exact ((h.permOp (kin_perm (L := L)) σ).smul _).add ih
  exact hs _

theorem norm_antisymm_le (φ : L2 d L n) : ‖A.antisymm d L n φ‖ ≤ ‖φ‖ := by
  rw [← A.starProjection_sector]
  exact Submodule.norm_starProjection_apply_le _ _

/-- A trigonometric polynomial belongs to the domain of `H_n`, with the obvious bound. -/
theorem exists_energy_cut (W : Interaction d R) (ψ : sector d L n) (M : ℝ) :
    ∃ v : sector d L n, (cut M ψ, v) ∈ (hamiltonianN W L n).graph ∧
      (∀ K, coeff (v : L2 d L n) K = (kin L K : ℂ) * coeff (cut M ψ : L2 d L n) K +
        coeff (A.mulPot W 1 (cut M ψ : L2 d L n)) K) ∧
      ‖v‖ ≤ (n * M ^ 2 + ‖(A.mulPot W 1 : L2 d L n →L[ℂ] L2 d L n)‖) * ‖ψ‖ := by
  set u : L2 d L n := (cut M ψ : sector d L n).1 with hu
  have hb (K : Fin n → Mode d) : ‖(kin L K : ℂ) * coeff u K‖ ^ 2 ≤
      (n * M ^ 2) ^ 2 * ‖coeff u K‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (kin_nonneg K)]
    by_cases hK : K ∈ modeSet L n M
    · gcongr
      · exact kin_nonneg K
      · exact kin_le_of_mem hK
    · rw [hu, coeff_cut_of_notMem ψ hK]; simp
  have hs := (C.hasSum_norm_coeff_sq u).mul_left ((n * M ^ 2) ^ 2)
  have hsum : Summable fun K => ‖(kin L K : ℂ) * coeff u K‖ ^ 2 :=
    hs.summable.of_nonneg_of_le (fun _ => by positivity) hb
  obtain ⟨T, hT⟩ := C.exists_coeff_eq (L := L) hsum
  have hTn : ‖T‖ ≤ n * M ^ 2 * ‖u‖ := by
    have h1 := C.hasSum_norm_coeff_sq T
    simp only [hT] at h1
    have h2 := hasSum_le hb h1 hs
    rw [← mul_pow] at h2
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2
  have hrel : A.EnergyRel W (kin L) 1 u (T + A.mulPot W 1 u) := by
    rw [A.energyRel_iff]
    intro K
    rw [C.coeff_add, hT]
  have hmem : T + A.mulPot W 1 u ∈ sector d L n := by
    rw [A.mem_sector_iff]
    intro σ
    have h1 := hrel.permOp kin_perm σ
    rw [A.mem_sector_iff.1 (cut M ψ).2 σ] at h1
    have h2 := h1.add ((hrel.smul ((Equiv.Perm.sign σ : ℤ) : ℂ)).smul (-1))
    rw [neg_one_smul, neg_one_smul, add_neg_cancel] at h2
    exact add_neg_eq_zero.1 h2.eq_zero
  refine ⟨⟨_, hmem⟩, ?_, fun K => ?_, ?_⟩
  · rw [hamiltonianN, A.graph_energyGraph]
    exact hrel
  · rw [← hT, ← C.coeff_add]
  · have hun : ‖u‖ ≤ ‖ψ‖ := norm_cut_le ψ M
    calc ‖T + A.mulPot W 1 u‖ ≤ n * M ^ 2 * ‖u‖ + ‖(A.mulPot W 1 : L2 d L n →L[ℂ] L2 d L n)‖ * ‖u‖ :=
          (norm_add_le _ _).trans (add_le_add hTn (ContinuousLinearMap.le_opNorm _ _))
      _ = (n * M ^ 2 + ‖(A.mulPot W 1 : L2 d L n →L[ℂ] L2 d L n)‖) * ‖u‖ := by ring
      _ ≤ _ := by gcongr

/-- Test vectors: the antisymmetrized plane waves. -/
theorem exists_test (W : Interaction d R) (K : Fin n → Mode d) :
    ∃ φ φ' : sector d L n, (φ, φ') ∈ (hamiltonianN W L n).graph ∧ ‖φ‖ ≤ 1 ∧
      ‖φ'‖ ≤ kin L K + ‖(A.mulPot W 1 : L2 d L n →L[ℂ] L2 d L n)‖ ∧
      ∀ g : sector d L n, coeff (g : L2 d L n) K = ⟪φ, g⟫_ℂ := by
  classical
  set e : L2 d L n := A.planeBasis d L n K with he
  have hen : ‖e‖ = 1 := (A.planeBasis d L n).orthonormal.1 K
  have hrel : A.EnergyRel W (kin L) 1 e ((kin L K : ℂ) • e + A.mulPot W 1 e) := by
    rw [A.energyRel_iff]
    intro K'
    rw [C.coeff_add, C.coeff_smul]
    by_cases h : K' = K
    · rw [h]
    · have h0 : coeff e K' = 0 := by
        rw [A.coeff_eq_inner]
        exact (A.planeBasis d L n).orthonormal.2 h
      rw [h0]; simp
  refine ⟨⟨_, A.antisymm_mem e⟩, ⟨_, A.antisymm_mem ((kin L K : ℂ) • e + A.mulPot W 1 e)⟩, ?_, ?_,
    ?_, fun g => ?_⟩
  · rw [hamiltonianN, A.graph_energyGraph]
    exact energyRel_antisymm hrel
  · exact (norm_antisymm_le e).trans hen.le
  · refine (norm_antisymm_le _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_smul, hen, mul_one, Complex.norm_real, Real.norm_of_nonneg (kin_nonneg K)]
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [hen, mul_one])
  · rw [A.coeff_eq_inner, Submodule.coe_inner, ← inner_conj_symm, ← A.inner_antisymm g.2,
      inner_conj_symm]

/-- (eq:approx) in terms of Fourier coefficients. -/
theorem exists_approx (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ψ : sector d L n), ‖ψ‖ = 1 → ∀ t h M e : ℝ, h ≠ 0 →
      ‖sectorPropagator W n t ψ - cut M (sectorPropagator W n t ψ)‖ ≤ e →
      ‖sectorPropagator W n (t + h) ψ - cut M (sectorPropagator W n (t + h) ψ)‖ ≤ e →
      ∃ F : L2 d L n, (∀ K ∉ modeSet L n M, coeff F K = 0) ∧ ∀ K,
        ‖coeff (F - A.mulPot W 1 (cut M (sectorPropagator W n t ψ) : L2 d L n)) K‖ ≤
          (2 * e / |h| + |h| * (C * (1 + M ^ 2))) * (C * (1 + kin L K)) := by
  set V := ‖(A.mulPot W 1 : L2 d L n →L[ℂ] L2 d L n)‖ with hV
  have hV0 : 0 ≤ V := norm_nonneg _
  refine ⟨1 + n + V, by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], fun ψ hψ t h M e hh h1 h2 => ?_⟩
  set B := 1 + (n : ℝ) + V with hB
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set D := sectorPropagator W n t ψ with hD
  have hD1 : ‖D‖ = 1 := by rw [hD, norm_sectorPropagator, hψ]
  have hDh : sectorPropagator W n (t + h) ψ = sectorPropagator W n h D := by
    rw [add_comm, sectorPropagator_add]
  obtain ⟨v, hv, hvc, hvn⟩ := exists_energy_cut W D M
  rw [hD1, mul_one] at hvn
  set u := cut M D with hu
  set D' := sectorPropagator W n (t + h) ψ with hD'
  set g : sector d L n := (Complex.I / h) • (cut M D' - u) - v with hg
  have he0 : 0 ≤ e := (norm_nonneg _).trans h1
  refine ⟨(g : L2 d L n) + A.mulPot W 1 (u : L2 d L n), fun K hK => ?_, fun K => ?_⟩
  · have e1 : coeff (g : L2 d L n) K = (Complex.I / h) * (coeff (cut M D' : L2 d L n) K -
        coeff (u : L2 d L n) K) - coeff (v : L2 d L n) K := by
      rw [hg, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sub, C.coeff_sub, C.coeff_smul,
        C.coeff_sub]
    rw [C.coeff_add, e1, hvc, hu, coeff_cut_of_notMem _ hK, coeff_cut_of_notMem _ hK]
    ring
  · rw [add_sub_cancel_right]
    obtain ⟨φ, φ', hφ, hφ1, hφ2, hφ3⟩ := exists_test (L := L) W K
    rw [hφ3]
    have hA := isSelfAdjoint_hamiltonianN (L := L) W n
    obtain ⟨φ₀, hφ₀, hφ₀'⟩ := LinearPMap.mem_graph_iff _ |>.1 hφ
    obtain ⟨u₀, hu₀, hu₀'⟩ := LinearPMap.mem_graph_iff _ |>.1 hv
    have h3 := norm_inner_quotient_le hA φ₀ u₀ h
    simp only at hφ₀ hφ₀' hu₀ hu₀'
    rw [hφ₀, hφ₀', hu₀, hu₀'] at h3
    have hfl : G.flow hA h u = sectorPropagator W n h u := rfl
    rw [hfl] at h3
    set q := sectorPropagator W n h u - u + (h : ℂ) • (Complex.I • v) with hq
    have hhB : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh
    have e2 : g = (Complex.I / h) • q + (Complex.I / h) •
        ((sectorPropagator W n h (D - u)) - (D' - cut M D')) := by
      have e3 : (Complex.I / h) • ((h : ℂ) • (Complex.I • v)) = -v := by
        rw [smul_smul, smul_smul]
        have : Complex.I / h * h * Complex.I = -1 := by
          rw [div_mul_cancel₀ _ hhB, Complex.I_mul_I]
        rw [this, neg_one_smul]
      rw [hq, smul_add, e3, map_sub, ← hDh, hg]
      module
    have hnI : ‖Complex.I / (h : ℂ)‖ = |h|⁻¹ := by
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_div]
    have hhp : 0 < |h| := abs_pos.2 hh
    have h4 : ‖⟪φ, (Complex.I / h) • q⟫_ℂ‖ ≤ |h| * (‖φ'‖ * ‖v‖) := by
      have e4 : ⟪φ, (Complex.I / h) • q⟫_ℂ = (Complex.I / h) * ⟪φ, q⟫_ℂ := 
        _root_.inner_smul_right (𝕜 := ℂ) (E := sector d L n) φ q (Complex.I / h)
      rw [e4, norm_mul, hnI]
      calc |h|⁻¹ * ‖⟪φ, q⟫_ℂ‖ ≤ |h|⁻¹ * (‖φ'‖ * ‖v‖ * h ^ 2) := by gcongr
        _ = |h| * (‖φ'‖ * ‖v‖) := by rw [← sq_abs h]; field_simp
    have h5 : ‖⟪φ, (Complex.I / h) • ((sectorPropagator W n h (D - u)) - (D' - cut M D'))⟫_ℂ‖ ≤
        2 * e / |h| := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_smul, hnI]
      have h6 : ‖(sectorPropagator W n h (D - u)) - (D' - cut M D')‖ ≤ 2 * e := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_sectorPropagator]
        linarith
      calc ‖φ‖ * (|h|⁻¹ * _) ≤ 1 * (|h|⁻¹ * (2 * e)) := by gcongr
        _ = 2 * e / |h| := by field_simp
    rw [e2, inner_add_right]
    have hk := kin_nonneg (L := L) K
    have h7 : ‖φ'‖ ≤ B * (1 + kin L K) := hφ2.trans (by rw [hB]; nlinarith)
    have h8 : ‖v‖ ≤ B * (1 + M ^ 2) := hvn.trans (by rw [hB]; nlinarith [sq_nonneg M])
    have h9 : 1 ≤ B * (1 + kin L K) := by rw [hB]; nlinarith
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    calc _ ≤ |h| * (‖φ'‖ * ‖v‖) + 2 * e / |h| := (norm_add_le _ _).trans (add_le_add h4 h5)
      _ ≤ |h| * (B * (1 + kin L K) * (B * (1 + M ^ 2))) + 2 * e / |h| * (B * (1 + kin L K)) := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) h9
      _ = _ := by ring

end NYMomentum.H

end
