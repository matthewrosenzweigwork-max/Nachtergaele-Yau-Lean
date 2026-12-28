module

public import NYMomentum.Lib.M.EigenSum
public import NYMomentum.Lib.I.ConstMult

/-!
# The variational lower bound for the partition function (2411-2413)

If the form of `K_n` in some nonzero `ψ ∈ H¹` is at most `E ‖ψ‖²`, then `Tr e^{-K_n} ≥ e^{-E}`: in an
eigenbasis some eigenvalue is at most `E`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- The local form is bounded below on `H¹`. -/
theorem exists_form_lower (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : L2 d L n) (D : Fin n → Fin d → L2 d L n),
      -C * ‖f‖ ^ 2 ≤ (localForm W m f f D D).re := by
  obtain ⟨M, hM⟩ := m.bdd
  obtain ⟨CV, hCV, hV⟩ := C.exists_symV_bound W m n
  refine ⟨(d * (M ^ 2 / βs) + |M|) * n + CV, by positivity, fun f D => ?_⟩
  have h1 := C.lower_bound hβ W m hM f D
  have h2 := (abs_le.1 (hV f)).1
  have h3 : 0 ≤ βs / 4 * ∑ j, ∑ i, ‖D j i‖ ^ 2 := by positivity
  linarith

theorem inner_smul_r (x y : sector d L n) (r : ℂ) : ⟪x, r • y⟫_ℂ = r * ⟪x, y⟫_ℂ :=
  inner_smul_right x y r

theorem inner_smul_l (x y : sector d L n) (r : ℂ) : ⟪r • x, y⟫_ℂ = conj r * ⟪x, y⟫_ℂ :=
  inner_smul_left x y r

/-- The local form splits along finitely many eigenvectors. -/
theorem localForm_split (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) {κ : Type*}
    (b : HilbertBasis κ ℂ (sector d L n)) (lam : κ → ℝ)
    (hb : ∀ k, (b k, (lam k : ℂ) • b k) ∈ (localK W m n).graph)
    (ψ : sector d L n) (c : κ → ℂ) (hc : ∀ k, c k = ⟪b k, ψ⟫_ℂ) {D : Fin n → Fin d → L2 d L n} (hD : IsMomentum (ψ : L2 d L n) D)
    (F : Finset κ) : ∃ Dr : Fin n → Fin d → L2 d L n,
      (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) D D).re =
        (localForm W m ((ψ - ∑ k ∈ F, c k • b k : sector d L n) : L2 d L n)
          ((ψ - ∑ k ∈ F, c k • b k : sector d L n) : L2 d L n) Dr Dr).re +
        ∑ k ∈ F, lam k * ‖c k‖ ^ 2 := by
  classical
  simp only [graph_localK hβ] at hb
  choose Db hDb hform using hb
  replace hform (k : κ) (φ : sector d L n) (Dφ : Fin n → Fin d → L2 d L n)
      (hφ : IsMomentum (φ : L2 d L n) Dφ) :
      localForm W m (φ : L2 d L n) (b k : L2 d L n) Dφ (Db k) = ⟪φ, (lam k : ℂ) • b k⟫_ℂ :=
    hform k φ Dφ hφ
  set S : sector d L n := ∑ k ∈ F, c k • b k with hS
  have hScoe : (S : L2 d L n) = ∑ k ∈ F, c k • (b k : L2 d L n) := by
    rw [hS]; simp
  have hDS : IsMomentum (S : L2 d L n) (∑ k ∈ F, c k • Db k) := by
    rw [hScoe]; exact I.isMomentum_sum F c hDb
  set r : sector d L n := ψ - S with hr
  have hDr : IsMomentum (r : L2 d L n) (D - ∑ k ∈ F, c k • Db k) := C.isMomentum_sub hD hDS
  refine ⟨D - ∑ k ∈ F, c k • Db k, ?_⟩
  set Dr := D - ∑ k ∈ F, c k • Db k with hDrdef
  set DS := ∑ k ∈ F, c k • Db k with hDSdef
  have hright (φ : sector d L n) (Dφ : Fin n → Fin d → L2 d L n) (hφ : IsMomentum (φ : L2 d L n) Dφ) :
      localForm W m (φ : L2 d L n) (S : L2 d L n) Dφ DS =
        ∑ k ∈ F, c k * ((lam k : ℂ) * ⟪φ, b k⟫_ℂ) := by
    rw [hScoe, hDSdef, I.localForm_sum_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hform k φ Dφ hφ, inner_smul_r]
  have hinS (k : κ) (hk : k ∈ F) : ⟪S, b k⟫_ℂ = conj (c k) := by
    rw [hS, sum_inner, Finset.sum_eq_single k]
    · rw [inner_smul_l, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]; simp
    · intro l _ hl
      rw [inner_smul_l, b.orthonormal.2 hl, mul_zero]
    · exact fun h => absurd hk h
  have hinr (k : κ) (hk : k ∈ F) : ⟪r, b k⟫_ℂ = 0 := by
    rw [hr, inner_sub_left, hinS k hk, hc, inner_conj_symm, sub_self]
  have h1 : localForm W m (r : L2 d L n) (S : L2 d L n) Dr DS = 0 := by
    rw [hright r Dr hDr]
    exact Finset.sum_eq_zero fun k hk => by rw [hinr k hk, mul_zero, mul_zero]
  have h2 : localForm W m (S : L2 d L n) (r : L2 d L n) DS Dr = 0 := by
    rw [← C.localForm_conj, h1, map_zero]
  have h3 : localForm W m (S : L2 d L n) (S : L2 d L n) DS DS =
      ((∑ k ∈ F, lam k * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [hright S DS hDS]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hinS k hk, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have e1 : (ψ : L2 d L n) = (r : L2 d L n) + (S : L2 d L n) := by
    rw [hr, Submodule.coe_sub, sub_add_cancel]
  have e2 : D = Dr + DS := by rw [hDrdef, sub_add_cancel]
  have hleft (g : L2 d L n) (Dg : Fin n → Fin d → L2 d L n) :
      localForm W m ((r : L2 d L n) + (S : L2 d L n)) g (Dr + DS) Dg =
        localForm W m (r : L2 d L n) g Dr Dg + localForm W m (S : L2 d L n) g DS Dg := by
    rw [← C.localForm_conj, C.localForm_add_right, map_add, C.localForm_conj, C.localForm_conj]
  have h4 : localForm W m (ψ : L2 d L n) (ψ : L2 d L n) D D =
      localForm W m (r : L2 d L n) (r : L2 d L n) Dr Dr +
        ((∑ k ∈ F, lam k * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [e1, e2, C.localForm_add_right, hleft, hleft, h1, h2, h3, add_zero, zero_add]
  rw [h4, Complex.add_re, Complex.ofReal_re]

/-- **Variational principle**: a trial vector with energy at most `E` gives `Tr e^{-K_n} ≥ e^{-E}`. -/
theorem exp_le_positiveTrace (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs)
    {B : sector d L n →L[ℂ] sector d L n}
    (hB : IsNegExp (localK W m n) (isSelfAdjoint_localK hβ W m n) B) {ψ : sector d L n}
    (h0 : ψ ≠ 0) {D : Fin n → Fin d → L2 d L n} (hD : IsMomentum (ψ : L2 d L n) D) {E : ℝ}
    (hE : (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) D D).re ≤ E * ‖ψ‖ ^ 2) :
    ENNReal.ofReal (Real.exp (-E)) ≤ B.positiveTrace := by
  classical
  obtain ⟨κ, b, lam, C₀, hb, hlow, -, -⟩ := exists_eigenbasis_localK hβ W m n
    (isSelfAdjoint_localK hβ W m n)
  obtain ⟨C₁, hC0, hC⟩ := exists_form_lower (L := L) hβ W m n
  have hb' (k : κ) : (b k, (lam k : ℂ) • b k) ∈ (localK W m n).graph := by
    obtain ⟨hk, h⟩ := hb k
    rw [← h]; exact LinearPMap.mem_graph (localK W m n) ⟨b k, hk⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k, lam k ≤ E := by
    by_contra! hlt
    set c : κ → ℂ := fun k => ⟪b k, ψ⟫_ℂ with hc
    have hcr (k : κ) : b.repr ψ k = c k := b.repr_apply_apply ψ k
    obtain ⟨k₀, hk₀⟩ : ∃ k, c k ≠ 0 := by
      by_contra! h
      exact h0 (b.repr.injective (lp.ext (funext fun k => by rw [hcr, h k, map_zero]; rfl)))
    set δ : ℝ := (lam k₀ - E) * ‖c k₀‖ ^ 2 with hδ
    have hδ0 : 0 < δ := mul_pos (sub_pos.2 (hlt k₀)) (by positivity)
    have hsum : HasSum (fun k => c k • b k) ψ :=
      (b.hasSum_repr ψ).congr_fun fun k => congrArg (· • b k) (hcr k).symm
    have hkey (F : Finset κ) (hF : k₀ ∈ F) :
        δ ≤ (C₁ + |E|) * ‖ψ - ∑ k ∈ F, c k • b k‖ ^ 2 := by
      obtain ⟨Dr, h1⟩ := localForm_split hβ W m b lam hb' ψ c (fun k => rfl) hD F
      have h2 := hC ((ψ - ∑ k ∈ F, c k • b k : sector d L n) : L2 d L n) Dr
      have h3 : ‖ψ‖ ^ 2 = ‖ψ - ∑ k ∈ F, c k • b k‖ ^ 2 + ∑ k ∈ F, ‖c k‖ ^ 2 := by
        have h5 : ‖∑ k ∈ F, c k • b k‖ ^ 2 = ∑ k ∈ F, ‖c k‖ ^ 2 := by
          rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
            b.orthonormal.inner_sum]
          push_cast
          exact Finset.sum_congr rfl fun k _ => by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        have h6 : ⟪ψ - ∑ k ∈ F, c k • b k, ∑ k ∈ F, c k • b k⟫_ℂ = 0 := by
          rw [inner_sum]
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [inner_smul_r, inner_sub_left, sum_inner, Finset.sum_eq_single k]
          · rw [inner_smul_l, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
            simp [hc]
          · intro l _ hl
            rw [inner_smul_l, b.orthonormal.2 hl, mul_zero]
          · exact fun h => absurd hk h
        have h7 := norm_add_sq (𝕜 := ℂ) (ψ - ∑ k ∈ F, c k • b k) (∑ k ∈ F, c k • b k)
        rw [h6, sub_add_cancel, h5] at h7
        rw [h7]; simp
      have h4 : δ ≤ ∑ k ∈ F, (lam k - E) * ‖c k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k => (lam k - E) * ‖c k‖ ^ 2)
          (fun k _ => mul_nonneg (sub_nonneg.2 (hlt k).le) (by positivity)) hF
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h4
      rw [Submodule.norm_coe] at h2
      have h8 : E * ‖ψ - ∑ k ∈ F, c k • b k‖ ^ 2 ≤ |E| * ‖ψ - ∑ k ∈ F, c k • b k‖ ^ 2 := by
        gcongr; exact le_abs_self E
      rw [h1, h3] at hE
      nlinarith
    have hlim : Tendsto (fun F : Finset κ => (C₁ + |E|) * ‖ψ - ∑ k ∈ F, c k • b k‖ ^ 2) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun F : Finset κ => ψ - ∑ k ∈ F, c k • b k) atTop (𝓝 (ψ - ψ)) :=
        tendsto_const_nhds.sub hsum
      rw [sub_self] at h1
      have h2 := ((h1.norm.pow 2).const_mul (C₁ + |E|))
      simpa using h2
    have h1 := ge_of_tendsto hlim ((eventually_ge_atTop {k₀}).mono fun F hF =>
      hkey F (hF (Finset.mem_singleton_self k₀)))
    exact absurd h1 (not_le.2 hδ0)
  rw [C.positiveTrace_isNegExp _ hlow hB b lam hb]
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hk₀))).trans
    (le_tsum (fun k => ENNReal.ofReal (Real.exp (-lam k))) k₀)

end NYMomentum.M

end
