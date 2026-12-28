module

public import NYMomentum.Lib.N.Tested
public import NYMomentum.Lib.I.Existence
public import NYMomentum.Defs.DensityMatrixN

/-!
# The expected error of the kinetic current (tex 2797-2804)
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.N

open B I

section General

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded linear functional on the operators commutes with the integral. -/
theorem integral_functional (τ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (hτ : ∀ A, ‖τ A‖ ≤ ‖A‖) (A : X → H →L[ℂ] H)
    (hA : Continuous A) :
    Integrable (fun x => τ (A x)) μ ∧ ∫ x, τ (A x) ∂μ = τ (∫ x, A x ∂μ) := by
  set σ : (H →L[ℂ] H) →L[ℂ] ℂ := τ.mkContinuous 1 fun B => by rw [one_mul]; exact hτ B
  have h : ∀ B, σ B = τ B := fun B => rfl
  refine ⟨?_, ?_⟩
  · exact (σ.continuous.comp hA).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact σ.integral_comp_comm (hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [CompleteSpace H] in
/-- Continuity of `c • (A - B)`. -/
theorem continuous_const_smul_sub (c : ℂ) (A B : X → H →L[ℂ] H) (hA : Continuous A)
    (hB : Continuous B) : Continuous fun x => c • (A x - B x) := (hA.sub hB).const_smul c

end General

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- `Tr(Γ n_p) = N_p`, a nonnegative real number. -/
theorem ev_occupation (Γ : DensityMatrix d L) (k : Mode d) :
    ev Γ (occupation L k) = (Γ.N k : ℂ) ∧ 0 ≤ Γ.N k := by
  have h : ev Γ (occupation L k) =
      (((annihilation (pw L k) ∘L Γ.op ∘L (annihilation (pw L k)).adjoint).positiveTrace.toReal : ℝ) : ℂ) :=
    ev_adjoint_comp_self Γ (annihilation (pw L k))
  have h2 : Γ.N k =
      (annihilation (pw L k) ∘L Γ.op ∘L (annihilation (pw L k)).adjoint).positiveTrace.toReal := by
    change (ev Γ (occupation L k)).re = _
    rw [h, Complex.ofReal_re]
  exact ⟨by rw [h, h2], h2 ▸ ENNReal.toReal_nonneg⟩

theorem continuous_kineticCurrent (S : Finset (Mode d)) (w : Mode d → ℂ) (i : Fin d) :
    Continuous fun x : Torus d L => kineticCurrent L S w i x := by
  unfold kineticCurrent
  simp only [gradField_eq, lapField_eq]
  exact continuous_const_smul_sub _ _ _ (continuous_adjoint_field_comp S _ _)
    (continuous_adjoint_field_comp S _ _)

/-- The expectation of the integrated kinetic current. -/
theorem integral_ev_kineticCurrent (Γ : DensityMatrix d L) (S : Finset (Mode d)) (w : Mode d → ℂ)
    (i : Fin d) :
    evₗ Γ (∫ x : Torus d L, kineticCurrent L S w i x) =
      ∑ k ∈ S, ((1 / 2 * ‖w k‖ ^ 2 * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k : ℝ) : ℂ) := by
  refine (congrArg (evₗ Γ) (integral_kineticCurrent S w i)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : evₗ Γ (occupation L k) = (Γ.N k : ℂ) := (evₗ_apply Γ _).trans (ev_occupation Γ k).1
  rw [map_smul, h, smul_eq_mul]
  push_cast; ring

/-- The error of the current over the modes in `S`. -/
theorem integral_current_sub (Γ : DensityMatrix d L) (S : Finset (Mode d)) (v w : Mode d → ℂ)
    (i : Fin d) :
    ∫ x : Torus d L, ContinuousLinearMap.trace
        (Γ.op ∘L (kineticCurrent L S v i x - kineticCurrent L S w i x)) =
      ∑ k ∈ S, ((1 / 2 * ((‖v k‖ ^ 2 - ‖w k‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 *
        Γ.N k) : ℝ) : ℂ) := by
  have hb : ∀ A : Fock d L →L[ℂ] Fock d L, ‖evₗ Γ A‖ ≤ ‖A‖ := fun A => by
    rw [evₗ_apply]; exact norm_ev_le Γ A
  have h1 : ∀ x : Torus d L, ContinuousLinearMap.trace
      (Γ.op ∘L (kineticCurrent L S v i x - kineticCurrent L S w i x)) =
      evₗ Γ (kineticCurrent L S v i x) - evₗ Γ (kineticCurrent L S w i x) := by
    intro x
    rw [← map_sub, evₗ_apply]
  have hv := integral_functional (μ := (volume : Measure (Torus d L))) (evₗ Γ) hb _
    (continuous_kineticCurrent S v i)
  have hw := integral_functional (μ := (volume : Measure (Torus d L))) (evₗ Γ) hb _
    (continuous_kineticCurrent S w i)
  rw [integral_congr_ae (.of_forall h1), integral_sub hv.1 hw.1]
  refine (congrArg₂ (· - ·) (hv.2.trans (integral_ev_kineticCurrent Γ S v i))
    (hw.2.trans (integral_ev_kineticCurrent Γ S w i))).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_sub]
  congr 1; ring

/-- Momenta leave every ball. -/
theorem eventually_le_norm_momentum (R : ℝ) :
    ∀ᶠ k : Mode d in cofinite, R ≤ ‖momentum L k‖ := by
  have h := I.tsum_gaussian_lt_top (d := d) (L := L) one_pos
  have hs : Summable fun k : Mode d => Real.exp (-(1 * ‖momentum L k‖ ^ 2)) := by
    refine (ENNReal.summable_toReal h.ne).congr fun k => ?_
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  filter_upwards [hs.tendsto_cofinite_zero.eventually_lt_const (Real.exp_pos (-(R ^ 2)))] with k hk
  rw [Real.exp_lt_exp, one_mul, neg_lt_neg_iff] at hk
  exact (le_abs_self R).trans (abs_lt_of_sq_lt_sq hk (norm_nonneg _)).le

theorem current_error (Γ : DensityMatrix d L) (i : Fin d) (φ : Space d → ℂ)
    {M : ℝ} (hφ : ∀ p, 2 * M ≤ ‖p‖ → ‖φ p‖ ≤ Real.exp (-M ^ 2))
    (h3 : ∑' k : Mode d, ENNReal.ofReal (‖momentum L k‖ ^ 3 * Γ.N k) < ∞) :
    (Summable fun k : Mode d =>
      (1 - ‖φ (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k) ∧
    Tendsto (fun S : Finset (Mode d) => ((L ^ d)⁻¹ : ℂ) * ∫ x : Torus d L, ContinuousLinearMap.trace
        (Γ.op ∘L (kineticCurrent L S 1 i x - kineticCurrent L S (fun k => φ (momentum L k)) i x)))
      atTop (𝓝 ((1 / 2 * (L ^ d)⁻¹ * ∑' k : Mode d,
        (1 - ‖φ (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k : ℝ) : ℂ)) ∧
    ((∀ k, Γ.N (-k) = Γ.N k) → (∀ p, φ (-p) = φ p) → (∀ p, (φ p).im = 0) →
      ∑' k : Mode d,
        (1 - ‖φ (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k = 0) := by
  set f : Mode d → ℝ := fun k =>
    (1 - ‖φ (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k with hf
  have hN : ∀ k, 0 ≤ Γ.N k := fun k => (ev_occupation Γ k).2
  have hm : Summable fun k : Mode d => ‖momentum L k‖ ^ 3 * Γ.N k := by
    refine (ENNReal.summable_toReal h3.ne).congr fun k => ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hN k))]
  have hsum : Summable f := by
    refine hm.of_norm_bounded_eventually ?_
    filter_upwards [eventually_le_norm_momentum (d := d) (L := L) (2 * M)] with k hk
    have h1 : ‖φ (momentum L k)‖ ≤ 1 := (hφ _ hk).trans
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _)))
    have h2 : |1 - ‖φ (momentum L k)‖ ^ 2| ≤ 1 := by
      have := pow_le_one₀ (n := 2) (norm_nonneg _) h1
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖φ (momentum L k)‖]
    have h4 : |(momentum L k).ofLp i| ≤ ‖momentum L k‖ := by
      simpa using PiLp.norm_apply_le (momentum L k) i
    rw [hf, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖momentum L k‖),
      abs_of_nonneg (hN k)]
    refine mul_le_mul_of_nonneg_right ?_ (hN k)
    calc |1 - ‖φ (momentum L k)‖ ^ 2| * |(momentum L k).ofLp i| * ‖momentum L k‖ ^ 2
        ≤ 1 * ‖momentum L k‖ * ‖momentum L k‖ ^ 2 := by gcongr
      _ = ‖momentum L k‖ ^ 3 := by ring
  refine ⟨hsum, ?_, fun hNs hφs _ => ?_⟩
  · have e : ∀ S : Finset (Mode d), ((L ^ d)⁻¹ : ℂ) * ∫ x : Torus d L, ContinuousLinearMap.trace
        (Γ.op ∘L (kineticCurrent L S 1 i x - kineticCurrent L S (fun k => φ (momentum L k)) i x)) =
        ((1 / 2 * (L ^ d)⁻¹ * ∑ k ∈ S, f k : ℝ) : ℂ) := by
      intro S
      rw [integral_current_sub]
      simp only [Pi.one_apply, norm_one, one_pow]
      rw [← Complex.ofReal_sum, ← Finset.mul_sum]
      change ((L : ℂ) ^ d)⁻¹ * ((1 / 2 * ∑ k ∈ S, f k : ℝ) : ℂ) = _
      push_cast
      ring
    simp only [e]
    have h : Tendsto (fun S : Finset (Mode d) => ∑ k ∈ S, f k) atTop (𝓝 (∑' k, f k)) := hsum.hasSum
    exact (Complex.continuous_ofReal.tendsto _).comp (h.const_mul _)
  · have hodd : ∀ k, f (-k) = -f k := by
      intro k
      have hmom : momentum L (-k) = -momentum L k := by
        ext j
        simp [momentum]
      simp only [hf, hmom, hφs, hNs, norm_neg, PiLp.neg_apply]
      ring
    have h1 : ∑' k, f (-k) = ∑' k, f k := (Equiv.neg (Mode d)).tsum_eq f
    rw [tsum_congr hodd, tsum_neg] at h1
    linarith

end NYMomentum.N

end
