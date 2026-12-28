module

public import NYMomentum.Defs.DensityMatrixEvolve
public import NYMomentum.Defs.Standing
public import NYMomentum.Lib.G.Block
public import NYMomentum.Lib.G.Evolve

/-!
# `t:main`(i) (tex 772-800)
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The propagator acts in each sector as the evolution of `H_n`. -/
theorem propagator_apply_flow (W : Interaction d R) (t : ℝ) (Ψ : Fock d L) (n : ℕ) :
    propagator W t Ψ n = flow (isSelfAdjoint_hamiltonianN W n) t (Ψ n) := A.propagator_apply W t Ψ n

/-- The propagator preserves vectors concentrated in one sector. -/
theorem propagator_single (W : Interaction d R) (t : ℝ) (χ : sector d L n) :
    propagator W t (lp.single 2 n χ) =
      lp.single 2 n (flow (isSelfAdjoint_hamiltonianN W n) t χ) := by
  refine lp.ext (funext fun k => ?_)
  rw [propagator_apply_flow]
  by_cases hk : k = n
  · subst hk
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ hk, lp.single_apply_ne _ _ _ hk, map_zero]

/-- The block of the evolved state. -/
theorem inner_evolve (W : Interaction d R) (Γ : DensityMatrix d L) (t : ℝ) (φ χ : sector d L n) :
    ⟪φ, (Γ.evolve W t).op (lp.single 2 n χ) n⟫_ℂ =
      ⟪flow (isSelfAdjoint_hamiltonianN W n) (-t) φ,
        block n Γ.op (flow (isSelfAdjoint_hamiltonianN W n) (-t) χ)⟫_ℂ := by
  change ⟪φ, propagator W t (Γ.op (propagator W (-t) (lp.single 2 n χ))) n⟫_ℂ = _
  rw [propagator_apply_flow, propagator_single, inner_flow, neg_neg, block_apply]

omit [Fact (0 < L)] in
/-- The symbol of `H_n` in the form used in `eq_zero_of_energyRel`. -/
theorem symbol_hamiltonianN (K : Fin n → Mode d) :
    (∑ j, ‖momentum L (K j)‖ ^ 2 / 2) = (1 / 2) * (∑ j, ‖momentum L (K j)‖ ^ 2) +
      (∑ j, ⟪(0 : Space d), momentum L (K j)⟫_ℝ) + 0 := by
  simp only [inner_zero_left, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `t:main`(i), for a state with a nonzero block in a sector `n ≥ 2`. -/
theorem lintegral_M_evolve_eq_top_of_block (W : Interaction d R) (hW : Standing W L)
    (Γ : DensityMatrix d L) (hn : 2 ≤ n) (hB0 : block n Γ.op ≠ 0) {a : ℝ} (ha : 0 < a) {s t : ℝ}
    (hst : s < t) : ∫⁻ τ in Set.Icc s t, (Γ.evolve W τ).M a = ∞ := by
  by_contra hfin
  have hBpos := isPositive_block (n := n) Γ.pos
  obtain ⟨κ, b, r, hr, hb⟩ := exists_eigenbasis hBpos
    (isCompactOperator_block Γ.pos (by rw [Γ.trace_one]; exact ENNReal.one_ne_top))
  obtain ⟨i, hi⟩ := exists_eigenvalue_ne_zero hB0 b r hb
  have hri : 0 < r i := lt_of_le_of_ne (hr i) hi.symm
  have h1 : ∀ τ, ENNReal.ofReal (r i) *
      expNormSq a (flow (isSelfAdjoint_hamiltonianN W n) τ (b i) : L2 d L n) ≤
        ENNReal.ofReal (L ^ d) * (Γ.evolve W τ).M a := fun τ =>
    moment_le (Γ.evolve W τ) a (V := flow (isSelfAdjoint_hamiltonianN W n) (-τ))
      (fun x y => by rw [inner_flow, neg_neg]) (inner_evolve W Γ τ) b r hr hb i
  have h2 : ∫⁻ τ in Set.Icc s t,
      expNormSq a (flow (isSelfAdjoint_hamiltonianN W n) τ (b i) : L2 d L n) ≠ ∞ := by
    have h3 := lintegral_mono (μ := volume.restrict (Set.Icc s t)) h1
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h3
    have h4 := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h3
    intro h5
    rw [h5, ENNReal.mul_top (by simpa using hri)] at h4
    exact h4 rfl
  have h3 : b i = 0 := eq_zero_of_lintegral_expNormSq W hW hn (1 / 2) 0 0 one_ne_zero
    symbol_hamiltonianN (isSelfAdjoint_hamiltonianN W n) (b i) ha hst h2
  have h4 := b.orthonormal.1 i
  rw [h3, norm_zero] at h4
  exact zero_ne_one h4

/-- `t:main`(i). -/
theorem lintegral_M_evolve_eq_top (W : Interaction d R) (hW : Standing W L) (Γ : DensityMatrix d L)
    (h2 : 0 < Γ.prob {n | 2 ≤ n}) {a : ℝ} (ha : 0 < a) {s t : ℝ} (hst : s < t) :
    ∫⁻ τ in Set.Icc s t, (Γ.evolve W τ).M a = ∞ := by
  obtain ⟨n, hn, hB0⟩ := exists_block_ne_zero Γ h2
  exact lintegral_M_evolve_eq_top_of_block W hW Γ hn hB0 ha hst

/-- `t:main`(i) for stationary states. -/
theorem M_eq_top_of_stationary (W : Interaction d R) (hW : Standing W L) (Γ : DensityMatrix d L)
    (hs : ∀ t, Γ.evolve W t = Γ) (h2 : 0 < Γ.prob {n | 2 ≤ n}) {a : ℝ} (ha : 0 < a) :
    Γ.M a = ∞ := by
  have h := lintegral_M_evolve_eq_top W hW Γ h2 ha zero_lt_one
  simp only [hs, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one] at h
  exact h

end NYMomentum.G

end
