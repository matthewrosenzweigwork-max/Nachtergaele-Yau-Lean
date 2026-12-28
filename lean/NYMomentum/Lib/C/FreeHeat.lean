module

public import NYMomentum.Lib.C.Peierls
public import NYMomentum.Defs.FreeInteraction
public import NYMomentum.Defs.HomK
public import NYMomentum.Support.GraphHomK

/-!
# The free heat operator on a sector

For the free gas `β_*/2 · T_n` the operator `e^{-β_* T_n / 2}` multiplies the Fourier coefficients
by `e^{-β_*/4 · ∑ p²}`; its trace is the Gaussian weight of any orthonormal basis of the sector.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs : ℝ}

/-- The graph of the free operator in Fourier space. -/
theorem mem_graph_free (u v : sector d L n) :
    (u, v) ∈ (homK (freeInteraction d) L (βs / 2) 0 0 n).graph ↔
      ∀ K, coeff (v : L2 d L n) K = ((βs / 4 * sqMom L K : ℝ) : ℂ) * coeff (u : L2 d L n) K := by
  rw [graph_homK]
  refine forall_congr' fun K => ?_
  have h1 (X : Config d L n) : pairPotential (freeInteraction d) X = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    simp [Interaction.periodic, freeInteraction]
  have h2 : βs / 2 * (∑ j, (‖momentum L (K j)‖ ^ 2 / 2 - ⟪(0 : Space d), momentum L (K j)⟫_ℝ) -
      0 * n) = βs / 4 * sqMom L K := by
    simp only [inner_zero_left, sub_zero, zero_mul, EuclideanSpace.real_norm_sq_eq]
    rw [← Finset.sum_div, sqMom]; ring
  beta_reduce
  rw [h2]
  simp only [h1, mul_zero, Complex.ofReal_zero, zero_mul, integral_zero, add_zero]

/-- The free operator is nonnegative. -/
theorem free_nonneg (hβ : 0 < βs) (u : (homK (freeInteraction d) L (βs / 2) 0 0 n).domain) :
    0 * ‖(u : sector d L n)‖ ^ 2 ≤
      RCLike.re ⟪homK (freeInteraction d) L (βs / 2) 0 0 n u, (u : sector d L n)⟫_ℂ := by
  rw [zero_mul]
  have h := (mem_graph_free (u : sector d L n) _).1 (LinearPMap.mem_graph _ u)
  have h1 := (planeBasis d L n).hasSum_inner_mul_inner
    ((homK (freeInteraction d) L (βs / 2) 0 0 n u : sector d L n) : L2 d L n)
    ((u : sector d L n) : L2 d L n)
  have h2 := Complex.hasSum_re h1
  refine h2.nonneg fun K => ?_
  rw [← inner_conj_symm, inner_planeBasis, inner_planeBasis, h K, map_mul, Complex.conj_ofReal,
    mul_assoc, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  have := sqMom_nonneg (L := L) K
  have := Complex.normSq_nonneg (coeff ((u : sector d L n) : L2 d L n) K)
  positivity

omit [Fact (0 < L)] in
/-- `∑ p²` is symmetric in the particles. -/
theorem sqMom_comp (σ : Equiv.Perm (Fin n)) (K : Fin n → Mode d) :
    sqMom L (K ∘ σ) = sqMom L K :=
  Equiv.sum_comp σ fun j => ∑ i, ((momentum L (K j)).ofLp i) ^ 2

/-- `e^{-β_* T_n / 2}` is a Fourier multiplier. -/
theorem coeff_free_negExp (hβ : 0 < βs)
    (hA : IsSelfAdjoint (homK (freeInteraction d) L (βs / 2) 0 0 n))
    {B : sector d L n →L[ℂ] sector d L n} (hB : IsNegExp _ hA B) (ψ : sector d L n)
    (K₀ : Fin n → Mode d) :
    coeff (B ψ : L2 d L n) K₀ =
      ((Real.exp (-(βs / 4 * sqMom L K₀)) : ℝ) : ℂ) * coeff (ψ : L2 d L n) K₀ := by
  set e : ℂ := ((Real.exp (-(βs / 4 * sqMom L K₀)) : ℝ) : ℂ) with he
  set g : sector d L n := B ψ - e • ψ with hg
  obtain ⟨hS, hinv⟩ := orbit_invariant K₀
  obtain ⟨f, hf, -, h1, h2⟩ := exists_truncation (g : L2 d L n) g.2 hS hinv
  -- the truncation is an eigenvector
  have hgr : ((⟨f, hf⟩ : sector d L n), ((βs / 4 * sqMom L K₀ : ℝ) : ℂ) • (⟨f, hf⟩ : sector d L n)) ∈
      (homK (freeInteraction d) L (βs / 2) 0 0 n).graph := by
    refine (mem_graph_free _ _).2 fun K => ?_
    change coeff (((βs / 4 * sqMom L K₀ : ℝ) : ℂ) • f) K = _ * coeff f K
    rw [coeff_smul]
    by_cases hK : K ∈ Set.range fun σ : Equiv.Perm (Fin n) => K₀ ∘ σ
    · obtain ⟨σ, rfl⟩ := hK
      simp only [sqMom_comp]
    · rw [h2 K hK, mul_zero, mul_zero]
  obtain ⟨⟨x, hx⟩, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1 hgr
  simp only at hx1 hx2
  subst hx1
  have hBf : B (⟨f, hf⟩ : sector d L n) = e • (⟨f, hf⟩ : sector d L n) :=
    isNegExp_apply_eigenvector hA (free_nonneg hβ) hB hx hx2
  have hpos := isPositive_of_isNegExp hA (free_nonneg hβ) hB
  have h3 : ⟪(⟨f, hf⟩ : sector d L n), g⟫_ℂ = 0 := by
    have e1 : ⟪(⟨f, hf⟩ : sector d L n), B ψ⟫_ℂ = ⟪B (⟨f, hf⟩ : sector d L n), ψ⟫_ℂ :=
      (hpos.isSymmetric (⟨f, hf⟩ : sector d L n) ψ).symm
    have e2 : ⟪(⟨f, hf⟩ : sector d L n), e • ψ⟫_ℂ = e * ⟪(⟨f, hf⟩ : sector d L n), ψ⟫_ℂ :=
      inner_smul_right (𝕜 := ℂ) (⟨f, hf⟩ : sector d L n) ψ e
    have e3 : ⟪e • (⟨f, hf⟩ : sector d L n), ψ⟫_ℂ = conj e * ⟪(⟨f, hf⟩ : sector d L n), ψ⟫_ℂ :=
      inner_smul_left (𝕜 := ℂ) (⟨f, hf⟩ : sector d L n) ψ e
    rw [hg, inner_sub_right, e1, hBf, e2, e3, he, Complex.conj_ofReal, sub_self]
  have h4 : ⟪f, f⟫_ℂ = ⟪f, (g : L2 d L n)⟫_ℂ := by
    rw [← (planeBasis d L n).tsum_inner_mul_inner f f,
      ← (planeBasis d L n).tsum_inner_mul_inner f (g : L2 d L n)]
    refine tsum_congr fun K => ?_
    by_cases hK : K ∈ Set.range fun σ : Equiv.Perm (Fin n) => K₀ ∘ σ
    · rw [inner_planeBasis, inner_planeBasis, h1 K hK]
    · rw [← inner_conj_symm, inner_planeBasis, h2 K hK]; simp
  have h5 : f = 0 := inner_self_eq_zero.1 (h4.trans h3)
  have h6 : coeff (g : L2 d L n) K₀ = 0 := by
    rw [← h1 K₀ ⟨1, rfl⟩, h5, coeff_zero]
  have h7 : (g : L2 d L n) = (B ψ : L2 d L n) - e • (ψ : L2 d L n) := rfl
  rw [h7, coeff_sub, coeff_smul] at h6
  exact sub_eq_zero.1 h6

/-- The trace of `e^{-β_* T_n / 2}` is the Gaussian weight of any orthonormal basis. -/
theorem positiveTrace_free (hβ : 0 < βs)
    (hA : IsSelfAdjoint (homK (freeInteraction d) L (βs / 2) 0 0 n))
    {B : sector d L n →L[ℂ] sector d L n} (hB : IsNegExp _ hA B) {κ : Type*}
    (b : HilbertBasis κ ℂ (sector d L n)) : B.positiveTrace = gaussWeight b (βs / 4) := by
  rw [(isPositive_of_isNegExp hA (free_nonneg hβ) hB).positiveTrace_eq_tsum b, gaussWeight]
  refine tsum_congr fun k => ?_
  have h1 := Complex.hasSum_re ((planeBasis d L n).hasSum_inner_mul_inner
    (b k : L2 d L n) (B (b k) : L2 d L n))
  have h2 (K : Fin n → Mode d) : (⟪(b k : L2 d L n), planeBasis d L n K⟫_ℂ *
      ⟪planeBasis d L n K, (B (b k) : L2 d L n)⟫_ℂ).re =
      ‖coeff (b k : L2 d L n) K‖ ^ 2 * Real.exp (-(βs / 4 * sqMom L K)) := by
    rw [← inner_conj_symm, inner_planeBasis, inner_planeBasis, coeff_free_negExp hβ hA hB,
      mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, mul_comm]
  simp only [h2] at h1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun K => by positivity) h1.summable, h1.tsum_eq]
  rfl

end NYMomentum.C

end
