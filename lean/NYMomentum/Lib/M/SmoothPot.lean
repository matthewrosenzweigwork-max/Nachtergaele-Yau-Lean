module

public import NYMomentum.Lib.M.Sobolev
public import NYMomentum.Lib.M.EigenSum
public import NYMomentum.Lib.L.Homog

/-!
# Moments of the canonical state for a smooth interaction (2681-2700)

For smooth `W` the periodic potential is smooth on the configuration torus, so the eigenfunctions of
`H_n` are bounded in every Sobolev space by a power of the eigenvalue; the Gibbs weights beat every
power.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The periodization of a smooth interaction is smooth. -/
theorem contDiff_periodic (W : Interaction d R)
    (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W.toFun) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun x : Fin d → ℝ => W.periodic L fun i => (x i : AddCircle L) := by
  refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
  obtain ⟨s, hs⟩ := A.exists_finset_eventually_translate_eq_zero (L := L) W x₀
  refine ContDiffAt.congr_of_eventuallyEq (f := fun x => ∑ k ∈ s,
    W.toFun (WithLp.toLp 2 x + WithLp.toLp 2 fun i => L * (k i : ℝ))) ?_
    (hs.mono fun x hx => (A.periodic_coe W x).trans (tsum_eq_sum hx))
  refine (ContDiff.sum fun k _ => hW.comp ?_).contDiffAt
  exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff).add contDiff_const

/-- `s V_n` for a smooth interaction, as a smooth function on the configuration torus. -/
noncomputable def potTest (W : Interaction d R)
    (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W.toFun) (s : ℝ) : Test d L n :=
  ⟨fun X => ((s * pairPotential W X : ℝ) : ℂ), by
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift _)
    unfold lift pairPotential
    refine Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_))
    have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin n → Fin d → ℝ => x i - x j := by
      fun_prop
    exact (contDiff_periodic (L := L) W hW).comp h⟩

theorem potTest_apply (W : Interaction d R) (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W.toFun)
    (s : ℝ) (X : Config d L n) :
    (potTest W hW s : Test d L n).1 X = ((s * pairPotential W X : ℝ) : ℂ) := by
  rw [potTest]

/-- Powers are dominated by the exponential on a half line. -/
theorem pow_mul_exp_le (C₀ : ℝ) (m : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ l : ℝ, -C₀ ≤ l →
    (1 + |l|) ^ m * Real.exp (-l) ≤ M * Real.exp (-(1 / 2 * l)) := by
  refine ⟨2 ^ m * m.factorial * Real.exp (1 / 2 + |C₀|), by positivity, fun l hl => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp ((1 + |l|) / 2) (by positivity) m
  have h2 : (1 + |l|) ^ m ≤ 2 ^ m * m.factorial * Real.exp ((1 + |l|) / 2) := by
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h1
    linarith
  have h3 : |l| ≤ l + 2 * |C₀| := by
    rcases abs_cases l with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      linarith [le_abs_self C₀, abs_nonneg C₀]
  calc (1 + |l|) ^ m * Real.exp (-l)
      ≤ 2 ^ m * m.factorial * Real.exp ((1 + |l|) / 2) * Real.exp (-l) := by gcongr
    _ = 2 ^ m * m.factorial * Real.exp ((1 + |l|) / 2 + -l) := by rw [Real.exp_add]; ring
    _ ≤ 2 ^ m * m.factorial * Real.exp (1 / 2 + |C₀| + -(1 / 2 * l)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        linarith
    _ = _ := by rw [Real.exp_add]; ring

omit [Fact (0 < L)] in
/-- The one-particle weights are bounded by the Sobolev weight. -/
theorem sum_rpow_le {r : ℝ} (hr : 0 < r) {s : ℕ} (hs : r ≤ 4 * s) (K : Fin n → Mode d) :
    ∑ j, ENNReal.ofReal (‖momentum L (K j)‖ ^ r) ≤ n * wt L s K ^ 2 := by
  have h (j : Fin n) : ENNReal.ofReal (‖momentum L (K j)‖ ^ r) ≤ wt L s K ^ 2 := by
    have h0 := C.sqMom_nonneg (L := L) K
    rw [wt, ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖momentum L (K j)‖ ^ 2 ≤ C.sqMom L K := by
      rw [← norm_sq_momentum_eq_sqMom]
      exact Finset.single_le_sum (f := fun j => ‖momentum L (K j)‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    calc ‖momentum L (K j)‖ ^ r = (‖momentum L (K j)‖ ^ 2) ^ (r / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; push_cast; ring
      _ ≤ (1 + C.sqMom L K) ^ (r / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ (1 + C.sqMom L K) ^ ((s * 2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      _ = _ := by rw [Real.rpow_natCast, pow_mul]
  refine (Finset.sum_le_sum fun j _ => h j).trans_eq ?_
  simp

/-- **Moments of the canonical state** of every order for a smooth interaction. -/
theorem r_poly (W : Interaction d R) (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W.toFun)
    {β : ℝ} (hβ : 0 < β) (n : ℕ) (Γ : DensityMatrix d L)
    (hΓ : IsCanonical (homK W L β 0 0) (isSelfAdjoint_homK W L hβ 0 0) n Γ) {r : ℝ} (hr : 0 < r) :
    ∑' k : Mode d, ENNReal.ofReal (‖momentum L k‖ ^ r * Γ.N k) < ∞ := by
  obtain ⟨κ, b, lam, C₀, hb, hlow, hlam, hsum⟩ := exists_eigenbasis_localK hβ W
    (I.constM L β 0 0) n (isSelfAdjoint_localK hβ W _ n)
  rw [← NYMomentum.L.homK_eq_localK_apply W hβ 0 0 n] at hb hlow
  obtain ⟨z, hz, hN⟩ := exists_canonical_occupation hΓ b lam hlow hb
  obtain ⟨s, hs⟩ := exists_nat_ge (r / 4)
  have hs' : r ≤ 4 * s := by linarith
  obtain ⟨B, hB, hsob⟩ := exists_sob_eigen_le (potTest (L := L) (n := n) W hW β) (half_pos hβ) s
  obtain ⟨M, hM, hexp⟩ := pow_mul_exp_le C₀ (2 * s)
  have hbd (i : κ) : sob s (b i : L2 d L n) ≤ B * ENNReal.ofReal ((1 + |lam i|) ^ (2 * s)) := by
    obtain ⟨hk, h⟩ := hb i
    refine hsob _ (A.mulPot W β (b i : L2 d L n)) (lam i) (b.orthonormal.1 i) ?_ fun K => ?_
    · filter_upwards [A.coeFn_mulPot W β (b i : L2 d L n)] with X hX
      rw [hX, potTest_apply]
    · have h1 : (b i, (lam i : ℂ) • b i) ∈ (homK W L β 0 0 n).graph := by
        rw [← h]; exact LinearPMap.mem_graph (homK W L β 0 0 n) ⟨b i, hk⟩
      rw [graph_homK] at h1
      have h2 := h1 K
      rw [A.integral_pot_eq_coeff] at h2
      have h3 : coeff (((lam i : ℂ) • b i : sector d L n) : L2 d L n) K =
          (lam i : ℂ) * coeff (b i : L2 d L n) K := A.coeff_smul _ _ _
      rw [← h3, h2]
      congr 3
      rw [← norm_sq_momentum_eq_sqMom, Finset.mul_sum]
      simp only [inner_zero_left, sub_zero, zero_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have hstep (i : κ) : ENNReal.ofReal (z * Real.exp (-lam i)) * ∑' K : Fin n → Mode d,
      (∑ j, ENNReal.ofReal (‖momentum L (K j)‖ ^ r)) *
        ENNReal.ofReal (‖coeff (b i : L2 d L n) K‖ ^ 2) ≤
      ENNReal.ofReal z * n * B * ENNReal.ofReal M *
        ENNReal.ofReal (Real.exp (-(1 / 2 * lam i))) := by
    have h1 : ∑' K : Fin n → Mode d, (∑ j, ENNReal.ofReal (‖momentum L (K j)‖ ^ r)) *
        ENNReal.ofReal (‖coeff (b i : L2 d L n) K‖ ^ 2) ≤ n * sob s (b i : L2 d L n) := by
      rw [sob, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun K => ?_
      refine (mul_le_mul_left (sum_rpow_le hr hs' K) _).trans_eq ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      ring
    calc _ ≤ ENNReal.ofReal (z * Real.exp (-lam i)) *
          (n * (B * ENNReal.ofReal ((1 + |lam i|) ^ (2 * s)))) := by
            gcongr; exact h1.trans (mul_le_mul_right (hbd i) _)
      _ = ENNReal.ofReal z * n * B *
          ENNReal.ofReal ((1 + |lam i|) ^ (2 * s) * Real.exp (-lam i)) := by
            rw [ENNReal.ofReal_mul hz.le, ENNReal.ofReal_mul (by positivity)]; ring
      _ ≤ ENNReal.ofReal z * n * B * ENNReal.ofReal (M * Real.exp (-(1 / 2 * lam i))) := by
            exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hexp _ (hlam i))) _
      _ = _ := by rw [ENNReal.ofReal_mul hM]; ring
  have h0 (k : Mode d) : ENNReal.ofReal (‖momentum L k‖ ^ r * Γ.N k) =
      ENNReal.ofReal (‖momentum L k‖ ^ r) * ENNReal.ofReal (Γ.N k) :=
    ENNReal.ofReal_mul (by positivity)
  simp_rw [h0]
  rw [hN]
  refine (tsum_le_tsum hstep).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top (lt_top_iff_ne_top.2 ?_) (hsum _ (by norm_num))
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.natCast_ne_top n)) hB) ENNReal.ofReal_ne_top

end NYMomentum.M

end
