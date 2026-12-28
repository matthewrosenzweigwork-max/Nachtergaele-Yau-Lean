module

public import NYMomentum.Lib.N.Box
public import NYMomentum.Defs.DensityMatrixGaussian
public import NYMomentum.Defs.DensityMatrixN

/-!
# Occupation numbers of the Gibbs state of the box potential

`Γ a_p^* = a_p^* Γ D` with `D = e^{-β(p²/2 - μ + n)}` on the `n`-particle sector, hence
`N_p ≤ e^{-β(p²/2 - μ)}` (tex 2746-2751).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.N

open B I

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- `Re Tr(Γ D) ≤ e₀` and `Re Tr(Γ D n_p) ≥ 0` give `N_p ≤ e₀`, if `Γ a_p^* = a_p^* Γ D`. -/
theorem N_le_of_creation (Γ : DensityMatrix d L) (k : Mode d) (c : ℕ → ℝ) (e₀ : ℝ)
    (hc0 : ∀ n, 0 ≤ c n) (hce : ∀ n, c n ≤ e₀) (hbd : ∀ n, |c n| ≤ e₀)
    (hcom : Γ.op ∘L (annihilation (pw L k)).adjoint =
      (annihilation (pw L k)).adjoint ∘L (Γ.op ∘L diagF c hbd)) : Γ.N k ≤ e₀ := by
  set a := annihilation (pw L k) with ha
  set D := diagF (d := d) (L := L) c hbd with hD
  have he : 0 ≤ e₀ := (hc0 0).trans (hce 0)
  have h1 : ev Γ (occupation L k) = ev Γ (D ∘L (a ∘L a.adjoint)) := by
    have hocc : occupation L k = a.adjoint ∘L a := rfl
    have hm : (Γ.op ∘L D) ∘L a ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Fock d L) (Fock d L)).finiteSubmodule := by
      rw [ContinuousLinearMap.comp_assoc]; exact I.op_comp_mem Γ _
    have h2 : Γ.op ∘L (a.adjoint ∘L a) = a.adjoint ∘L ((Γ.op ∘L D) ∘L a) := by
      rw [← ContinuousLinearMap.comp_assoc, hcom, ContinuousLinearMap.comp_assoc]
    have h3 : ((Γ.op ∘L D) ∘L a) ∘L a.adjoint = Γ.op ∘L (D ∘L (a ∘L a.adjoint)) := by
      rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
    rw [ev, ev, hocc, h2, ← h3]
    exact ContinuousLinearMap.trace_comp_comm _ hm
  have h4 : a ∘L a.adjoint = ContinuousLinearMap.id ℂ _ - occupation L k := by
    have h3 := car (pw L k) (pw L k)
    rw [inner_self_eq_norm_sq_to_K, norm_pw] at h3
    rw [eq_sub_iff_add_eq]
    refine h3.trans ?_
    simp
  have h5 : ev Γ (occupation L k) = ev Γ D - ev Γ (D ∘L occupation L k) := by
    rw [h1, h4, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, ev_sub]
  -- `Tr(Γ D n_p) ≥ 0`
  have h6 : 0 ≤ (ev Γ (D ∘L occupation L k)).re := by
    have hs : ∀ n, |√(c n)| ≤ √e₀ := fun n => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hce n)
    set S := diagF (d := d) (L := L) (fun n => √(c n)) hs with hS
    have hSS : D = S ∘L S := by
      refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => ?_)
      change D Ψ n = S (S Ψ) n
      rw [hD, hS, diagF_apply, diagF_apply, diagF_apply, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hc0 n)]
    have h7 : D ∘L occupation L k = S ∘L (occupation L k ∘L S) := by
      rw [hSS, ContinuousLinearMap.comp_assoc, hS, diagF_comp_occupation]
    have h8 : ev Γ (S ∘L (occupation L k ∘L S)) = ev Γ ((a ∘L S).adjoint ∘L (a ∘L S)) := by
      have h9 : (a ∘L S).adjoint ∘L (a ∘L S) = S ∘L (occupation L k ∘L S) := by
        have hSadj : S.adjoint = S := diagF_adjoint _ _
        rw [ContinuousLinearMap.adjoint_comp, hSadj]
        rfl
      rw [h9]
    rw [h7, h8, ev_adjoint_comp_self, Complex.ofReal_re]
    exact ENNReal.toReal_nonneg
  -- `Tr(Γ D) ≤ e₀`
  have h10 : (ev Γ D).re ≤ e₀ := by
    have hs : ∀ n, |√(e₀ - c n)| ≤ √e₀ := fun n => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith [hc0 n])
    set F := diagF (d := d) (L := L) (fun n => √(e₀ - c n)) hs with hF
    have hFF : F.adjoint ∘L F = (e₀ : ℂ) • ContinuousLinearMap.id ℂ (Fock d L) - D := by
      have hFadj : F.adjoint = F := diagF_adjoint _ _
      rw [hFadj]
      refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => ?_)
      change F (F Ψ) n = (e₀ : ℂ) • Ψ n - D Ψ n
      rw [hD, hF, diagF_apply, diagF_apply, diagF_apply, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by linarith [hce n]), Complex.ofReal_sub, sub_smul]
    have h11 : (ev Γ (F.adjoint ∘L F)).re = e₀ - (ev Γ D).re := by
      rw [hFF, ev_sub, ev_smul, ev_one, mul_one, Complex.sub_re, Complex.ofReal_re]
    have h12 : 0 ≤ (ev Γ (F.adjoint ∘L F)).re := by
      rw [ev_adjoint_comp_self, Complex.ofReal_re]
      exact ENNReal.toReal_nonneg
    linarith
  change (ev Γ (occupation L k)).re ≤ e₀
  rw [h5, Complex.sub_re]
  linarith

/-- `N_p ≤ e^{βμ - β|p|²/2}` for the Gibbs state of a potential with `W_L ≡ 1`. -/
theorem box_N_le (W : Interaction d R) (h1 : ∀ x, W.periodic L x = 1) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {Γ : DensityMatrix d L}
    (hΓ : IsGrandCanonical (homK W L β μ 0) (isSelfAdjoint_homK W L hβ μ 0) Γ) (hd : 1 ≤ d)
    (k : Mode d) : Γ.N k ≤ Real.exp (β * μ - β * ‖momentum L k‖ ^ 2 / 2) := by
  obtain ⟨B, hB, -, hop⟩ := hΓ
  choose Bf hBf _ _ using fun n => NYMomentum.trace_localK (L := L) hd hβ
    (freeInteraction d) (constM L β μ 0) n
  have hBB : ∀ n, B n = ((Real.exp (-shiftC β n) : ℝ) : ℂ) • Bf n := fun n =>
    C.isNegExp_unique _ (hB n) (box_negExp W h1 hβ μ n (hBf n)).1
  set E := modeE L β μ 0 k with hE
  have hEk : -E = β * μ - β * ‖momentum L k‖ ^ 2 / 2 := by
    rw [hE, modeE, inner_zero_left]; ring
  rw [← hEk]
  set c : ℕ → ℝ := fun n => Real.exp (-(E + β * n)) with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => (Real.exp_pos _).le
  have hce : ∀ n, c n ≤ Real.exp (-E) := fun n => by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : 0 ≤ β * (n : ℝ) := mul_nonneg hβ.le (Nat.cast_nonneg _)
    linarith
  have hbd : ∀ n, |c n| ≤ Real.exp (-E) := fun n => by
    rw [abs_of_nonneg (hc0 n)]; exact hce n
  refine N_le_of_creation Γ k c _ hc0 hce hbd ?_
  -- the shifted pull-through relation on the sectors
  have hpull : ∀ n, B (n + 1) ∘L creS n (pw L k) =
      ((c n : ℝ) : ℂ) • (creS n (pw L k) ∘L B n) := by
    intro n
    have h := I.negExp_creS hβ (constM L β μ 0) (planeBasis_mem_localGraph hβ μ 0 k) hBf n
    change Bf (n + 1) ∘L creS n (oneV (A.planeBasis d L 1 fun _ => k)) =
      ((Real.exp (-E) : ℝ) : ℂ) • (creS n (oneV (A.planeBasis d L 1 fun _ => k)) ∘L Bf n) at h
    rw [oneV_planeBasis] at h
    rw [hBB, hBB, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, h, smul_smul,
      smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2
    rw [hc, ← Real.exp_add, ← Real.exp_add, shiftC_succ]
    congr 1; ring
  refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => ?_)
  change Γ.op ((annihilation (pw L k)).adjoint Ψ) n =
    (annihilation (pw L k)).adjoint (Γ.op (diagF c hbd Ψ)) n
  cases n with
  | zero => rw [hop, creation_zero, creation_zero, map_zero, smul_zero]
  | succ n =>
    have h := congrArg (fun T => T (Ψ n)) (hpull n)
    change B (n + 1) (creS n (pw L k) (Ψ n)) =
      ((c n : ℝ) : ℂ) • creS n (pw L k) (B n (Ψ n)) at h
    rw [creation_succ, hop, creation_succ, hop, diagF_apply, map_smul, map_smul, map_smul, h,
      smul_comm]

end NYMomentum.N

end
