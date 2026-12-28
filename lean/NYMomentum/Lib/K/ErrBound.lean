module

public import NYMomentum.Lib.K.Freeze
public import NYMomentum.Lib.K.SymV

/-!
# The freezing error at one translation

(2264-2349): the freezing error at `y` is bounded by the oscillation of the multipliers near `y` and
by the numbers of particles and the kinetic energy near `y`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs R : ℝ}

/-- The local square oscillation of the multipliers. -/
def qy (m : Multipliers d L βs) (ρ : ℝ) (y : Torus d L) : ℝ := ∫ x, ib L ρ y x * dd m y x ^ 2

omit [Fact (0 < L)] in
theorem BW.add {b c : Torus d L → ℝ} (hb : BW b) (hc : BW c) : BW fun x => b x + c x := by
  obtain ⟨B, hB⟩ := hb.2
  obtain ⟨C, hC⟩ := hc.2
  exact ⟨hb.1.add hc.1, B + C, fun x => (abs_add_le _ _).trans (add_le_add (hB x) (hC x))⟩

omit [Fact (0 < L)] in
theorem BW.const_mul {b : Torus d L → ℝ} (hb : BW b) (c : ℝ) : BW fun x => c * b x := by
  obtain ⟨B, hB⟩ := hb.2
  refine ⟨hb.1.const_mul c, |c| * B, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)

theorem dd_nonneg (m : Multipliers d L βs) (y x : Torus d L) : 0 ≤ dd m y x := by
  unfold dd; positivity

theorem bw_dd {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) (y : Torus d L) : BW (dd m y) := by
  refine ⟨?_, 6 * C₀, fun x => ?_⟩
  · unfold dd
    exact ((continuous_abs.measurable.comp (m.meas.2.2.sub_const _)).add
      (m.meas.2.1.sub_const _).norm).add (continuous_abs.measurable.comp (m.meas.1.sub_const _))
  · have h1 := hm x
    have h2 := hm y
    have h3 : |m.β x - m.β y| ≤ 2 * C₀ := (abs_sub _ _).trans (by linarith [h1.2.2, h2.2.2])
    have h4 : ‖m.ξ x - m.ξ y‖ ≤ 2 * C₀ := (norm_sub_le _ _).trans (by linarith [h1.2.1, h2.2.1])
    have h5 : |m.ζ x - m.ζ y| ≤ 2 * C₀ := (abs_sub _ _).trans (by linarith [h1.1, h2.1])
    rw [abs_of_nonneg (dd_nonneg m y x), dd]
    linarith

omit [Fact (0 < L)] in
theorem bw_sq {b : Torus d L → ℝ} (hb : BW b) : BW fun x => b x ^ 2 := by
  have h := hb.mul hb
  simpa only [← sq] using h

theorem bw_ibdd {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) (ρ : ℝ) (y : Torus d L) :
    BW fun x => ib L ρ y x * dd m y x ^ 2 := (bw_ib ρ y).mul (bw_sq (bw_dd hm y))

theorem BW.integrable {b : Torus d L → ℝ} (hb : BW b) : Integrable b :=
  integrable_of_bdd hb.1 hb.2.choose_spec

theorem qy_nonneg (m : Multipliers d L βs) (ρ : ℝ) (y : Torus d L) : 0 ≤ qy m ρ y :=
  integral_nonneg fun _ => mul_nonneg (ib_nonneg _ _ _) (sq_nonneg _)

/-- Larger balls. -/
theorem ib_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') (y x : Torus d L) : ib L ρ y x ≤ ib L ρ' y x := by
  rcases le_or_gt ‖rep (x - y)‖ ρ with h1 | h1
  · rw [ib, ib, ind_of_le h1, ind_of_le (h1.trans h)]
  · rw [ib, ind_of_lt h1]; exact ib_nonneg _ _ _

theorem qy_mono {m : Multipliers d L βs} {C₀ : ℝ} (hm : PB m C₀) {ρ ρ' : ℝ} (h : ρ ≤ ρ')
    (y : Torus d L) : qy m ρ y ≤ qy m ρ' y :=
  integral_mono (bw_ibdd hm ρ y).integrable (bw_ibdd hm ρ' y).integrable fun x =>
    mul_le_mul_of_nonneg_right (ib_mono h y x) (sq_nonneg _)

/-- The densities are integrable with bounded weights. -/
theorem integrable_nw {w : Torus d L → ℝ} (hw : BW w) (ψ : L2 d L (n + 1)) :
    Integrable fun X => w (X 0) * ‖ψ X‖ ^ 2 :=
  ((Lp.memLp ψ).integrable_norm_pow (by norm_num)).bdd_mul
    (hw.1.comp (measurable_pi_apply 0)).aestronglyMeasurable
    (ae_of_all _ fun X => hw.2.choose_spec (X 0))

theorem nw_add {w w' : Torus d L → ℝ} (hw : BW w) (hw' : BW w') (ψ : L2 d L (n + 1)) :
    nw (fun x => w x + w' x) ψ = nw w ψ + nw w' ψ := by
  rw [nw, nw, nw, ← mul_add, ← integral_add (integrable_nw hw ψ) (integrable_nw hw' ψ)]
  simp only [add_mul]

theorem nw_const_mul (c : ℝ) (w : Torus d L → ℝ) (ψ : L2 d L (n + 1)) :
    nw (fun x => c * w x) ψ = c * nw w ψ := by
  have h : ∫ X : Config d L (n + 1), c * w (X 0) * ‖ψ X‖ ^ 2 =
      c * ∫ X : Config d L (n + 1), w (X 0) * ‖ψ X‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun X => mul_assoc _ _ _)
  rw [nw, nw, h]
  ring

theorem nw_mono {w w' : Torus d L → ℝ} (hw : BW w) (hw' : BW w') (h : ∀ x, w x ≤ w' x)
    (ψ : L2 d L (n + 1)) : nw w ψ ≤ nw w' ψ :=
  mul_le_mul_of_nonneg_left (integral_mono (integrable_nw hw ψ) (integrable_nw hw' ψ) fun X =>
    mul_le_mul_of_nonneg_right (h (X 0)) (sq_nonneg _)) (by positivity)

theorem nw_nonneg {w : Torus d L → ℝ} (h : ∀ x, 0 ≤ w x) (ψ : L2 d L (n + 1)) : 0 ≤ nw w ψ :=
  mul_nonneg (by positivity) (integral_nonneg fun X => mul_nonneg (h _) (sq_nonneg _))

/-- The squared norm of a one-particle function as an integral. -/
theorem norm_sq_H1 (f : H1 d L) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h := @inner_self_eq_norm_sq ℂ _ _ _ _ f
  rw [← h, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun X => @inner_self_eq_norm_sq ℂ _ _ _ _ (f X))

/-- The interaction centred at `z` with a boxed function near `y`, with a weight (2294-2314). -/
theorem norm_wz_mulH_le (W : Interaction d R) (hL : 2 * R < L) {M : ℝ}
    (hM : ∀ x, |W.toFun x| ≤ M) {g : Cc d} {F ρ : ℝ} (hF : ∀ x, ‖g.1 x‖ ≤ F)
    (hg : ∀ x, ρ < ‖x‖ → g.1 x = 0) {b : Torus d L → ℝ} (hb : BW b) (y z : Torus d L) :
    ‖wz W z (mulH b (tf L g y))‖ ≤
      M * F * ib L (ρ + R) y z * √(∫ x, ib L ρ y x * b x ^ 2) := by
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hQ : 0 ≤ ∫ x, ib L ρ y x * b x ^ 2 :=
    integral_nonneg fun x => mul_nonneg (ib_nonneg _ _ _) (sq_nonneg _)
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (by positivity) (ib_nonneg _ _ _))
    (Real.sqrt_nonneg _))
  rw [norm_sq_H1, mul_pow, Real.sq_sqrt hQ, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
    (((bw_ib ρ y).mul (bw_sq hb)).integrable.const_mul _) ?_
  filter_upwards [wz_ae W z (mulH b (tf L g y)), mulH_ae hb (tf L g y), tf_ae g y] with x h1 h2 h3
  rw [h1, h2, h3, J.periodic_eq_rep W hL]
  rcases le_or_gt ‖rep (x - y)‖ ρ with h4 | h4
  · rcases le_or_gt ‖rep (x - z)‖ R with h5 | h5
    · have h6 : ib L (ρ + R) y z = 1 := by
        refine ind_of_le ?_
        have h7 := norm_rep_sub_le z x y
        rw [norm_rep_sub_comm z x] at h7
        linarith
      rw [h6, ib, ind_of_le h4, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_one, one_mul, ← sq_abs (b x), ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      calc |W.toFun (rep (x - z))| * (|b x| * ‖g.1 (rep (x - y))‖) ≤ M * (|b x| * F) := by
            gcongr
            · exact hM _
            · exact hF _
        _ = M * F * |b x| := by ring
    · rw [interaction_eq_zero W h5]
      simp only [Complex.ofReal_zero, zero_mul, norm_zero]
      exact (zero_pow two_ne_zero).trans_le (mul_nonneg (sq_nonneg _)
        (mul_nonneg (ib_nonneg _ _ _) (sq_nonneg _)))
  · rw [hg _ h4]
    simp only [mul_zero, norm_zero]
    exact (zero_pow two_ne_zero).trans_le (mul_nonneg (sq_nonneg _)
      (mul_nonneg (ib_nonneg _ _ _) (sq_nonneg _)))

/-- The case without weight. -/
theorem norm_wz_tf_le (W : Interaction d R) (hL : 2 * R < L) {M : ℝ}
    (hM : ∀ x, |W.toFun x| ≤ M) {g : Cc d} {F ρ v : ℝ} (hF : ∀ x, ‖g.1 x‖ ≤ F)
    (hg : ∀ x, ρ < ‖x‖ → g.1 x = 0) (hv : ∀ y : Torus d L, ∫ x, ib L ρ y x ≤ v)
    (y z : Torus d L) : ‖wz W z (tf L g y)‖ ≤ M * F * ib L (ρ + R) y z * √v := by
  have h := norm_wz_mulH_le W hL hM hF hg BW.one y z
  have e : mulH (fun _ : Torus d L => (1 : ℝ)) (tf L g y) = tf L g y := by
    refine Lp.ext ?_
    filter_upwards [mulH_ae BW.one (tf L g y)] with x hx
    rw [hx, Complex.ofReal_one, one_mul]
  rw [e] at h
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (mul_nonneg (by positivity) (ib_nonneg _ _ _)))
  simpa using hv y

end NYMomentum.K

end
