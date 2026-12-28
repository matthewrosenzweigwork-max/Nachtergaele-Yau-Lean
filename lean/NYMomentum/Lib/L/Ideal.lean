module

public import NYMomentum.Lib.I.Existence
public import NYMomentum.Lib.L.State
public import NYMomentum.Lib.Shared.GaussianLattice

/-!
# The ideal gas (tex 1984-1993)

(e:ideal): `∑_n Tr e^{-sT_n + bn} ≤ exp(C_s e^b L^d)` for `L ≥ 1`. The same bound holds for the diagonal
elements in any orthonormal bases of the sectors, by Jensen's inequality in the plane-wave expansion.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.L

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

theorem idealC_pos {s : ℝ} (hs : 0 < s) : 0 < idealC d s := by
  unfold idealC; positivity

omit [Fact (0 < L)] in
/-- The momentum sum of the ideal gas. -/
theorem tsum_gaussian_le {s : ℝ} (hs : 0 < s) (hL : 1 ≤ L) :
    ∑' k : Mode d, ENNReal.ofReal (Real.exp (-(s / 2 * ‖momentum L k‖ ^ 2))) ≤
      ENNReal.ofReal (idealC d s * L ^ d) := by
  obtain ⟨h1, h2⟩ := Shared.gaussian_lattice_sum_le (d := d) (half_pos hs) hL
  have hLd : 0 < L ^ d := by positivity
  simp only [← neg_mul]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (Real.exp_pos _).le) h1]
  refine ENNReal.ofReal_le_ofReal ?_
  rwa [inv_mul_le_iff₀ hLd, mul_comm] at h2

/-- One sector: `∑_k e^{-s⟨v_k, T v_k⟩} ≤ G^n / n!`. -/
theorem sector_sum_le {s : ℝ} (hs : 0 < s) {κ : Type*} (v : HilbertBasis κ ℂ (sector d L n))
    (hv : ∀ k, ∃ D, IsMomentum (v k : L2 d L n) D) :
    ∑' k, ENNReal.ofReal (Real.exp (-(s * kin (v k : L2 d L n)))) ≤
      ENNReal.ofReal ((n.factorial : ℝ)⁻¹) *
        (∑' k : Mode d, ENNReal.ofReal (Real.exp (-(s / 2 * ‖momentum L k‖ ^ 2)))) ^ n := by
  refine le_trans ?_ (I.gaussWeight_le v (s / 2))
  rw [C.gaussWeight]
  refine _root_.tsum_le_tsum fun k => ?_
  obtain ⟨D, hD⟩ := hv k
  have h1 := C.hasSum_norm_coeff_sq (v k : L2 d L n)
  rw [show ‖(v k : L2 d L n)‖ = 1 from v.orthonormal.1 k, one_pow] at h1
  obtain ⟨h2, h3⟩ := C.exp_neg_le_tsum (fun K => by positivity) h1 (fun K => C.sqMom_nonneg K)
    (hasSum_kin hD) (half_pos hs).le
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun K => by positivity) h2, kin_eq hD]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h3)
  congr 1; ring

/-- All sectors, for every `L > 0`. -/
theorem ideal_sum_le_exp {s : ℝ} (hs : 0 < s) (b : ℝ) {κ : ℕ → Type}
    (v : ∀ n, HilbertBasis (κ n) ℂ (sector d L n))
    (hv : ∀ n k, ∃ D, IsMomentum (v n k : L2 d L n) D) :
    ∑' i : Σ n, κ n, ENNReal.ofReal
        (Real.exp (-(s * kin (v i.1 i.2 : L2 d L i.1)) + b * i.1)) ≤
      ENNReal.ofReal (Real.exp (Real.exp b *
        (∑' k : Mode d, ENNReal.ofReal (Real.exp (-(s / 2 * ‖momentum L k‖ ^ 2)))).toReal)) := by
  set G := ∑' k : Mode d, ENNReal.ofReal (Real.exp (-(s / 2 * ‖momentum L k‖ ^ 2))) with hG
  have hGt : G ≠ ∞ := (I.tsum_gaussian_lt_top (half_pos hs)).ne
  have he : HasSum (fun n : ℕ => (Real.exp b * G.toReal) ^ n / n.factorial)
      (Real.exp (Real.exp b * G.toReal)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  rw [tsum_sigma fun (n : ℕ) (k : κ n) =>
    ENNReal.ofReal (Real.exp (-(s * kin (v n k : L2 d L n)) + b * n)), ← he.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) he.summable]
  refine _root_.tsum_le_tsum fun n => ?_
  have h1 (k : κ n) : ENNReal.ofReal (Real.exp (-(s * kin (v n k : L2 d L n)) + b * n)) =
      ENNReal.ofReal (Real.exp b ^ n) * ENNReal.ofReal (Real.exp (-(s * kin (v n k : L2 d L n)))) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.exp_add, mul_comm, mul_comm b, Real.exp_natCast_mul]
  simp only [h1]
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (sector_sum_le hs (v n) (hv n)) _).trans_eq ?_
  rw [← hG, ← ENNReal.ofReal_toReal hGt, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  rw [mul_pow]; ring

theorem ideal_sum_lt_top {s : ℝ} (hs : 0 < s) (b : ℝ) {κ : ℕ → Type}
    (v : ∀ n, HilbertBasis (κ n) ℂ (sector d L n))
    (hv : ∀ n k, ∃ D, IsMomentum (v n k : L2 d L n) D) :
    ∑' i : Σ n, κ n, ENNReal.ofReal
        (Real.exp (-(s * kin (v i.1 i.2 : L2 d L i.1)) + b * i.1)) < ∞ :=
  (ideal_sum_le_exp hs b v hv).trans_lt ENNReal.ofReal_lt_top

/-- (e:ideal) for the diagonal elements in orthonormal bases of the sectors. -/
theorem ideal_sum_le {s : ℝ} (hs : 0 < s) (b : ℝ) (hL : 1 ≤ L) {κ : ℕ → Type}
    (v : ∀ n, HilbertBasis (κ n) ℂ (sector d L n))
    (hv : ∀ n k, ∃ D, IsMomentum (v n k : L2 d L n) D) :
    ∑' i : Σ n, κ n, ENNReal.ofReal
        (Real.exp (-(s * kin (v i.1 i.2 : L2 d L i.1)) + b * i.1)) ≤
      ENNReal.ofReal (Real.exp (idealC d s * Real.exp b * L ^ d)) := by
  refine (ideal_sum_le_exp hs b v hv).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (tsum_gaussian_le (d := d) hs hL)
  have hc := idealC_pos (d := d) hs
  rw [ENNReal.toReal_ofReal (by positivity)] at h1
  calc Real.exp b * _ ≤ Real.exp b * (idealC d s * L ^ d) := by gcongr
    _ = _ := by ring

/-- Eigenvalues of the ideal exponent `sT - bn`. -/
theorem free_eigenvalue {s : ℝ} (hs : 0 < s) (b : ℝ) {ψ : sector d L n} (hψ : ‖ψ‖ = 1) {lam : ℝ}
    (h : (ψ, (lam : ℂ) • ψ) ∈ (localK (freeInteraction d) (I.constM L s (b / s) 0) n).graph) :
    lam = s * kin (ψ : L2 d L n) - b * n := by
  have h0 := h
  rw [graph_localK hs] at h0
  obtain ⟨D, hD, -⟩ := h0
  rw [← I.homK_eq_localK hs, I.mem_graph_homK] at h
  have h1 := C.hasSum_norm_coeff_sq (ψ : L2 d L n)
  rw [show ‖(ψ : L2 d L n)‖ = 1 from hψ, one_pow] at h1
  have h2 (K : Fin n → Mode d) : lam * ‖coeff (ψ : L2 d L n) K‖ ^ 2 =
      s / 2 * (C.sqMom L K * ‖coeff (ψ : L2 d L n) K‖ ^ 2) -
        b * n * ‖coeff (ψ : L2 d L n) K‖ ^ 2 := by
    have h3 := h K
    rw [show (((lam : ℂ) • ψ : sector d L n) : L2 d L n) = (lam : ℂ) • (ψ : L2 d L n) from rfl,
      C.coeff_smul] at h3
    by_cases h4 : coeff (ψ : L2 d L n) K = 0
    · simp [h4]
    · have h5 : lam = I.homSym L s (b / s) 0 K := by exact_mod_cast mul_right_cancel₀ h4 h3
      rw [h5, I.homSym, C.sqMom]
      simp only [inner_zero_left, sub_zero, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div]
      field_simp
  have h6 := h1.mul_left lam
  have h7 := ((hasSum_kin hD).mul_left (s / 2)).sub (h1.mul_left (b * n))
  have h8 := (h6.congr_fun fun K => (h2 K).symm).unique h7
  rw [mul_one] at h8
  rw [h8, kin_eq hD]; ring

/-- (e:ideal) as a statement on traces. -/
theorem ideal_trace_le {s : ℝ} (hs : 0 < s) (b : ℝ) (hL : 1 ≤ L)
    {B : ∀ n, sector d L n →L[ℂ] sector d L n}
    (hB : ∀ n, IsNegExp _ (isSelfAdjoint_homK (freeInteraction d) L hs (b / s) 0 n) (B n)) :
    ∑' n, (B n).positiveTrace ≤
      ENNReal.ofReal (Real.exp (idealC d s * Real.exp b * L ^ d)) := by
  obtain ⟨κ, v, lam, hgr, hv⟩ :=
    exists_eigenbases hs (freeInteraction d) (I.constM L s (b / s) (0 : Space d))
  have hD (n : ℕ) (k : κ n) : ∃ D, IsMomentum (v n k : L2 d L n) D := by
    have h := hgr ⟨n, k⟩
    rw [graph_localK hs] at h
    obtain ⟨D, hD, -⟩ := h
    exact ⟨D, hD⟩
  refine le_trans (le_of_eq ?_) (ideal_sum_le hs b hL v hD)
  rw [tsum_sigma fun (n : ℕ) (k : κ n) =>
    ENNReal.ofReal (Real.exp (-(s * kin (v n k : L2 d L n)) + b * n))]
  refine tsum_congr fun n => ?_
  rw [(hv n (B n) ((isNegExp_congr (homK_eq_localK_apply _ hs _ _ n) _ _ _).1 (hB n))).2]
  refine tsum_congr fun k => ?_
  rw [free_eigenvalue hs b ((v n).orthonormal.1 k) (hgr ⟨n, k⟩)]
  congr 2; ring

end NYMomentum.L

end
