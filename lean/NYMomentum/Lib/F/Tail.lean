module

public import NYMomentum.Lib.F.QVanish
public import NYMomentum.Lib.F.Density

/-!
# Exclusion of an exponential tail

Second half of the proof of t:large (tex 1721-1887): a limit measure `ν` with limit data satisfies (eq:limtail).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.F

open Shared

variable {d : ℕ} {R : ℝ}

/-- the momentum tail in the variable `ξ = p/2π` -/
theorem δ_scaled (μ : Measure (Space d)) (M : ℝ) : MState.δ (scaled μ) ((2 * Real.pi)⁻¹ * M) = μ.real {p | M < ‖p‖} := by
  have hp : 0 < (2 * Real.pi)⁻¹ := inv_pos.2 Real.two_pi_pos
  have hm : MeasurableSet (KB d ((2 * Real.pi)⁻¹ * M) : Set (Space d))ᶜ := (isClosed_closedBall.measurableSet).compl
  rw [MState.δ, scaled, map_measureReal_apply measurable_scale hm]
  congr 1
  ext p
  simp only [Set.mem_preimage, Set.mem_compl_iff, KB, mem_closedBall, dist_zero_right, not_le, Set.mem_ofPred_eq, norm_smul,
    Real.norm_of_nonneg hp.le]
  exact mul_lt_mul_iff_right₀ hp

/-- the tail bound for a measure dominated by `ν` (e:dom) -/
theorem sqrt_δ_scaled_le {μ ν : Measure (Space d)} [IsFiniteMeasure ν] {C : ℝ≥0∞} (hC : C ≠ ∞) (h : μ ≤ C • ν) {K : ℝ≥0} {b M : ℝ}
    (hb : ENNReal.ofReal (Real.exp (b * M)) * ν {p | M < ‖p‖} ≤ K) :
    √(MState.δ (scaled μ) ((2 * Real.pi)⁻¹ * M)) ≤ √(C.toReal * K) * Real.exp (-(Real.pi * b) * ((2 * Real.pi)⁻¹ * M)) := by
  have h1 : Real.exp (b * M) * ν.real {p | M < ‖p‖} ≤ K := by
    have h2 := ENNReal.toReal_mono ENNReal.coe_ne_top hb
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.coe_toReal] at h2
  have h2 : μ.real {p | M < ‖p‖} ≤ C.toReal * ν.real {p | M < ‖p‖} := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC (measure_ne_top _ _)) (h _)
  have h3 : μ.real {p | M < ‖p‖} ≤ C.toReal * K * Real.exp (-(Real.pi * b) * ((2 * Real.pi)⁻¹ * M)) ^ 2 := by
    have h4 : Real.exp (-(Real.pi * b) * ((2 * Real.pi)⁻¹ * M)) ^ 2 = (Real.exp (b * M))⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]
      congr 1
      have := Real.pi_ne_zero
      push_cast
      field_simp
    rw [h4]
    refine h2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h1
  rw [δ_scaled]
  refine (Real.sqrt_le_sqrt h3).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]

/-- Every limit measure with limit data satisfies (eq:limtail). -/
theorem tailBlowUp_of_limitData (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (φ : Mollifier d) (ν : Measure (Space d))
    [IsFiniteMeasure ν] (D : LimitData W φ ν) : TailBlowUp ν := by
  by_contra hcon
  rw [TailBlowUp] at hcon
  push Not at hcon
  obtain ⟨b, hb, hcon⟩ := hcon
  rw [ENNReal.tendsto_nhds_top_iff_nnreal] at hcon
  push Not at hcon
  obtain ⟨K, hK⟩ := hcon
  obtain ⟨M, hM, hM'⟩ := exists_seq_forall_of_frequently (hK.and_eventually (eventually_ge_atTop (0 : ℝ)))
  have hp : 0 < (2 * Real.pi)⁻¹ := inv_pos.2 Real.two_pi_pos
  have hc : 0 < Real.pi * b := mul_pos Real.pi_pos hb
  set N : ℕ → ℝ := fun i => (2 * Real.pi)⁻¹ * M i with hNdef
  have hN : ∀ i, 0 ≤ N i := fun i => mul_nonneg hp.le (hM' i).2
  have hN' : Tendsto N atTop atTop := hM.const_mul_atTop hp
  have hfin : ∀ {m : Measure (Space d)}, m ≤ D.C • ν → IsFiniteMeasure m := fun {m} hm =>
    ⟨(hm Set.univ).trans_lt (ENNReal.mul_lt_top D.C_ne_top.lt_top (measure_lt_top ν _))⟩
  have hμ := hfin D.dom
  have hμp := hfin D.domp
  have hμm := hfin D.domm
  obtain ⟨C₁, h₁, e₁⟩ := MState.err_le hN hc fun i => sqrt_δ_scaled_le D.C_ne_top D.dom (hM' i).1
  obtain ⟨C₂, h₂, e₂⟩ := MState.err_le hN hc fun i => sqrt_δ_scaled_le D.C_ne_top D.domp (hM' i).1
  obtain ⟨C₃, h₃, e₃⟩ := MState.err_le hN hc fun i => sqrt_δ_scaled_le D.C_ne_top D.domm (hM' i).1
  have hle : ∀ (C' : ℝ), C' ≤ C₁ + C₂ + C₃ → ∀ i,
      C' * Real.exp (-(Real.pi * b / 2) * N i) ≤ (C₁ + C₂ + C₃) * Real.exp (-(Real.pi * b / 2) * N i) := fun C' h i =>
    mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  have hB := (toM D.state).pairL_eq_conj hd W φ (rep_toM D.state) (rep_toM D.statep) (rep_toM D.statem) hN hN' (half_pos hc)
    (fun i => (e₁ i).trans (hle C₁ (by linarith) i)) (fun i => (e₂ i).trans (hle C₂ (by linarith) i))
    (fun i => (e₃ i).trans (hle C₃ (by linarith) i)) D.ℓ D.cp D.cm D.weak
  have h0 : ∀ f g : OneP d, D.state.a f (D.state.a g D.state.Ω) = 0 := by
    intro f g
    obtain ⟨v, hv⟩ := anS_surj D.state f
    obtain ⟨u, hu⟩ := anS_surj D.state g
    rw [← hv, ← hu]
    exact (toM D.state).an_an_eq_zero hd W hW hB hN hN' (half_pos hc) e₁ u v
  exact D.pos.ne' (measure_univ_eq_zero D.state φ (a_ccLp_eq_zero D.state hd h0))

end NYMomentum.F

end
