module

public import NYMomentum.Lib.B.SectorTrace

/-!
# Reduction of `M_a(Γ)` to wave functions

`L^d M_a(Γ) = ∑_m ∑_p e^{a|p|} Tr(Π_m Γ Π_m n_p)`, and the lower bound by
`∑ᵢ rᵢ ‖vᵢ‖²_{a,n}` for a spectral decomposition `(r, v)` of `Π_n Γ Π_n`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- `⟪Ψ, n_p Ψ⟫ = ‖a_p Ψ‖²`. -/
theorem re_inner_occupation (k : Mode d) (Ψ : Fock d L) :
    (⟪Ψ, occupation L k Ψ⟫_ℂ).re = ‖annihilation (pw L k) Ψ‖ ^ 2 := by
  change (⟪Ψ, (annihilation (pw L k)).adjoint (annihilation (pw L k) Ψ)⟫_ℂ).re = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Parseval's identity in `ℝ≥0∞`. -/
theorem tsum_ofReal_norm_inner_sq {ι : Type*} (b : HilbertBasis ι ℂ (Fock d L)) (Φ : Fock d L) :
    ∑' i, ENNReal.ofReal (‖⟪Φ, b i⟫_ℂ‖ ^ 2) = ENNReal.ofReal (‖Φ‖ ^ 2) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner Φ Φ)
  have h1 (i : ι) : (⟪Φ, b i⟫_ℂ * ⟪b i, Φ⟫_ℂ).re = ‖⟪Φ, b i⟫_ℂ‖ ^ 2 := by
    rw [← inner_conj_symm (b i) Φ, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h2 : (⟪Φ, Φ⟫_ℂ).re = ‖Φ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  simp only [h1, h2] at h
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable]

/-- The mean occupation number of a density matrix, sector by sector. -/
theorem ofReal_N_eq (Γ : DensityMatrix d L) (k : Mode d) :
    ENNReal.ofReal (Γ.N k) = ∑' m : ℕ, ENNReal.ofReal (ContinuousLinearMap.trace
      ((sectorProj d L {m} ∘L Γ.op ∘L sectorProj d L {m}) ∘L occupation L k)).re :=
  ofReal_trace_eq_tsum_sectors Γ.pos (by rw [Γ.trace_one]; exact ENNReal.one_ne_top) k

/-- `L^d M_a(Γ) = ∑_p e^{a|p|} N_p(Γ)`. -/
theorem volume_mul_M (Γ : DensityMatrix d L) (a : ℝ) :
    ENNReal.ofReal (L ^ d) * Γ.M a =
      ∑' k : Mode d, ENNReal.ofReal (Real.exp (a * ‖momentum L k‖) * Γ.N k) := by
  have hL : 0 < L ^ d := pow_pos Fact.out d
  rw [DensityMatrix.M, ← mul_assoc, ← ENNReal.ofReal_mul hL.le, mul_inv_cancel₀ hL.ne',
    ENNReal.ofReal_one, one_mul]

/-- The equality in (e:positivity). -/
theorem volume_mul_M_eq_tsum (Γ : DensityMatrix d L) (a : ℝ) :
    ENNReal.ofReal (L ^ d) * Γ.M a = ∑' m : ℕ, ∑' k : Mode d,
        ENNReal.ofReal (Real.exp (a * ‖momentum L k‖) * (ContinuousLinearMap.trace
          ((sectorProj d L {m} ∘L Γ.op ∘L sectorProj d L {m}) ∘L occupation L k)).re) := by
  rw [volume_mul_M, _root_.tsum_comm]
  refine tsum_congr fun k => ?_
  simp only [ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [ofReal_N_eq, ENNReal.tsum_mul_left]

/-- `Tr(Π_n T Π_n n_p) = ∑ᵢ rᵢ ⟪vᵢ, n_p vᵢ⟫` for a spectral decomposition of `Π_n T Π_n`. -/
theorem ofReal_trace_compress {T : Fock d L →L[ℂ] Fock d L} (hT : T.IsPositive)
    (ht : T.positiveTrace ≠ ∞) (k : Mode d) {ι : Type*} (r : ι → ℝ) (v : ι → sector d L n)
    (hr : ∀ i, 0 ≤ r i)
    (h : ∀ φ χ : sector d L n, HasSum (fun i => (r i : ℂ) * (⟪φ, v i⟫_ℂ * ⟪v i, χ⟫_ℂ))
      ⟪φ, T (lp.single 2 n χ) n⟫_ℂ) :
    ENNReal.ofReal (ContinuousLinearMap.trace
        ((sectorProj d L {n} ∘L T ∘L sectorProj d L {n}) ∘L occupation L k)).re =
      ∑' i, ENNReal.ofReal (r i) * ENNReal.ofReal
        (⟪(lp.single 2 n (v i) : Fock d L), occupation L k (lp.single 2 n (v i))⟫_ℂ).re := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Fock d L)
  set A := annihilation (pw L k) with hA
  have h1 (x : Fock d L) : ENNReal.ofReal
      (⟪x, (sectorProj d L {n} ∘L T ∘L sectorProj d L {n}) x⟫_ℂ).re =
      ∑' i, ENNReal.ofReal (r i) * ENNReal.ofReal (‖⟪(lp.single 2 n (v i) : Fock d L), x⟫_ℂ‖ ^ 2) := by
    have h2 := Complex.hasSum_re (h (x n) (x n))
    have h3 (i : ι) : ((r i : ℂ) * (⟪x n, v i⟫_ℂ * ⟪v i, x n⟫_ℂ)).re =
        r i * ‖⟪(lp.single 2 n (v i) : Fock d L), x⟫_ℂ‖ ^ 2 := by
      rw [inner_single, ← inner_conj_symm (x n) (v i), mul_comm (conj _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [h3] at h2
    rw [inner_compress, ← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun i => mul_nonneg (hr i) (by positivity)) h2.summable]
    exact tsum_congr fun i => ENNReal.ofReal_mul (hr i)
  rw [ofReal_trace_comp_occupation (compress_isPositive hT n)
    (compress_positiveTrace_ne_top hT ht n) k b]
  simp only [h1]
  rw [_root_.tsum_comm]
  refine tsum_congr fun i => ?_
  rw [ENNReal.tsum_mul_left, re_inner_occupation, ← tsum_ofReal_norm_inner_sq b]
  simp only [ContinuousLinearMap.adjoint_inner_right]

/-- The lower bound in (e:positivity). -/
theorem tsum_expNormSq_le (Γ : DensityMatrix d L) (a : ℝ) {ι : Type*} (r : ι → ℝ)
    (v : ι → sector d L n) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ φ χ : sector d L n, HasSum (fun i => (r i : ℂ) * (⟪φ, v i⟫_ℂ * ⟪v i, χ⟫_ℂ))
      ⟪φ, Γ.op (lp.single 2 n χ) n⟫_ℂ) :
    ∑' i, ENNReal.ofReal (r i) * expNormSq a (v i : L2 d L n) ≤
      ENNReal.ofReal (L ^ d) * Γ.M a := by
  rw [volume_mul_M_eq_tsum]
  refine le_trans (le_of_eq ?_) (_root_.le_tsum _ n)
  simp only [← tsum_exp_inner_occupation, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.tsum_mul_left]
  rw [_root_.tsum_comm]
  refine tsum_congr fun k => ?_
  rw [ofReal_trace_compress Γ.pos (by rw [Γ.trace_one]; exact ENNReal.one_ne_top) k r v hr h,
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => mul_left_comm _ _ _

end NYMomentum.B

end
