module

public import NYMomentum.Lib.A.SectorPerm
public import NYMomentum.Lib.B.CAR
public import NYMomentum.Lib.C.MulOp
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The interaction with one distinguished particle

`pairOp W f` multiplies by `W(x₀ - x₁)` and integrates the particle `1` against `conj f`. It is the
exact form of `∫ dz a_z* a(W_z f) a_z` on wave functions, and it computes the commutator of `a(f)`
with the pair potential on antisymmetric functions.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ}

/-- The potential centred at `z`, as a continuous function on the torus. -/
def potC (W : Interaction d R) (z : Torus d L) : C(Torus d L, ℂ) :=
  ⟨fun x => (W.periodic L (x - z) : ℂ), Complex.continuous_ofReal.comp
    ((A.continuous_periodic W).comp (continuous_id.sub continuous_const))⟩

/-- `potC` depends continuously on the centre. -/
theorem continuous_potC (W : Interaction d R) : Continuous (potC W : Torus d L → C(Torus d L, ℂ)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : Torus d L × Torus d L => (W.periodic L (p.2 - p.1) : ℂ)
    exact Complex.continuous_ofReal.comp
      ((A.continuous_periodic W).comp (continuous_snd.sub continuous_fst)))

/-- Multiplication of a one-particle function by the potential centred at `z`. -/
def wz (W : Interaction d R) (z : Torus d L) : H1 d L →L[ℂ] H1 d L :=
  Lp.multiplicationOperator (ContinuousMap.toLp (E := ℂ) ∞ volume ℂ (potC W z))

/-- Pointwise formula for `wz`. -/
theorem wz_ae (W : Interaction d R) (z : Torus d L) (f : H1 d L) :
    (wz W z f : Torus d L → ℂ) =ᵐ[volume] fun x => (W.periodic L (x - z) : ℂ) * f x := by
  filter_upwards [Lp.multiplicationOperator_ae
    (ContinuousMap.toLp (E := ℂ) ∞ volume ℂ (potC W z)) f,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (volume : Measure (Torus d L)) (potC W z)]
    with x h1 h2
  rw [wz, h1, h2, smul_eq_mul]
  rfl

/-- `wz` depends continuously on the centre. -/
theorem continuous_wz (W : Interaction d R) (f : H1 d L) :
    Continuous fun z : Torus d L => wz W z f := by
  have h : ∀ a b : Lp ℂ ∞ (volume : Measure (Torus d L)),
      ‖Lp.multiplicationOperator a f - Lp.multiplicationOperator b f‖ ≤ ‖f‖ * ‖a - b‖ := by
    intro a b
    have := Lp.norm_multiplicationOperator_apply_le (a - b) f
    rw [Lp.multiplicationOperator_sub] at this
    rw [mul_comm]
    exact this
  have h2 : Continuous fun a : Lp ℂ ∞ (volume : Measure (Torus d L)) =>
      Lp.multiplicationOperator a f :=
    (LipschitzWith.of_dist_le_mul (K := ‖f‖₊) fun a b => by
      rw [dist_eq_norm, dist_eq_norm]; exact h a b).continuous
  exact h2.comp ((ContinuousMap.toLp (E := ℂ) ∞ (volume : Measure (Torus d L)) ℂ).continuous.comp
    (continuous_potC W))

/-- The potential between the particle `0` and the particle `j + 1`. -/
def potF (W : Interaction d R) (j : Fin n) (X : Config d L (n + 1)) : ℝ :=
  W.periodic L (X 0 - X j.succ)

/-- `potF` is bounded and measurable. -/
theorem bddMeas_potF (W : Interaction d R) (j : Fin n) :
    C.BddMeas (potF W j : Config d L (n + 1) → ℝ) := by
  have hc : Continuous (potF W j : Config d L (n + 1) → ℝ) :=
    (A.continuous_periodic W).comp ((continuous_apply _).sub (continuous_apply _))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact NYMomentum.C.bddMeas_of_bound hc.measurable
    (C := C) (Eventually.of_forall fun X => hC X (Set.mem_univ X))

/-- Multiply by `W(x₀ - x₁)` and integrate the particle `1` against `conj f`. -/
def pairOp (W : Interaction d R) (f : H1 d L) : L2 d L (n + 2) →L[ℂ] L2 d L (n + 1) :=
  (ins 1 f).adjoint ∘L C.mulOp (potF W 0)

/-- Matrix elements of `pairOp`. -/
theorem inner_pairOp (W : Interaction d R) (f : H1 d L) (Φ : L2 d L (n + 1)) (Ψ : L2 d L (n + 2)) :
    ⟪Φ, pairOp W f Ψ⟫_ℂ = ⟪ins 1 f Φ, C.mulOp (potF W 0) Ψ⟫_ℂ := by
  rw [pairOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- **The elementary identity.** On products, `pairOp` is an integral over the position of the
distinguished particle. -/
theorem inner_ins_pairOp (W : Interaction d R) (f u w : H1 d L) (Φ : L2 d L n)
    (Ψ : L2 d L (n + 1)) :
    Integrable (fun z => conj (u z) * w z * ⟪Φ, contr (wz W z f) Ψ⟫_ℂ) ∧
    ∫ z, conj (u z) * w z * ⟪Φ, contr (wz W z f) Ψ⟫_ℂ = ⟪ins 0 u Φ, pairOp W f (ins 0 w Ψ)⟫_ℂ := by
  set F : Config d L (n + 2) → ℂ := fun X =>
    (potF W 0 X : ℂ) * (conj (ins 1 f (ins 0 u Φ) X) * ins 0 w Ψ X) with hF
  have hi : Integrable F := C.integrable_mulOp (bddMeas_potF W 0) _ _
  have hi2 : Integrable (fun p : Torus d L × Config d L (n + 1) => F (Fin.cons p.1 p.2))
      ((volume : Measure (Torus d L)).prod volume) :=
    (measurePreserving_cons.integrable_comp_emb measurableEmbedding_cons).2 hi
  have h1 : ⟪ins 0 u Φ, pairOp W f (ins 0 w Ψ)⟫_ℂ =
      ∫ z : Torus d L, ∫ Y : Config d L (n + 1), F (Fin.cons z Y) := by
    rw [inner_pairOp, C.inner_mulOp (bddMeas_potF W 0),
      ← measurePreserving_cons.integral_comp measurableEmbedding_cons, integral_prod _ hi2]
  have h2 : ∀ᵐ p : Torus d L × Config d L (n + 1) ∂(volume.prod volume),
      F (Fin.cons p.1 p.2) = conj (u p.1) * w p.1 *
        ((W.periodic L (p.2 0 - p.1) : ℂ) * (conj (f (p.2 0) * Φ (p.2 ∘ Fin.succAbove 0)) *
          Ψ p.2)) := by
    filter_upwards [measurePreserving_cons.quasiMeasurePreserving.ae
      ((ins_ae 1 f (ins 0 u Φ)).and ((ae_removeNth 1 (ins_ae 0 u Φ)).and (ins_ae 0 w Ψ)))]
      with p hp
    have e1 : (Fin.cons p.1 p.2 : Config d L (n + 2)) ∘ Fin.succAbove 0 = p.2 := by
      funext i; simp
    have e2 : ((Fin.cons p.1 p.2 : Config d L (n + 2)) ∘ Fin.succAbove 1) ∘ Fin.succAbove 0 =
        p.2 ∘ Fin.succAbove 0 := by
      funext i
      simp only [Function.comp_apply, Fin.succAbove_zero]
      rw [show (1 : Fin (n + 2)) = Fin.succ 0 from rfl, Fin.succ_succAbove_succ, Fin.cons_succ,
        Fin.succAbove_zero]
    have e3 : ((Fin.cons p.1 p.2 : Config d L (n + 2)) ∘ Fin.succAbove 1) 0 = p.1 := by
      simp only [Function.comp_apply]
      rw [show (1 : Fin (n + 2)) = Fin.succ 0 from rfl, Fin.succ_succAbove_zero, Fin.cons_zero]
    have e4 : (Fin.cons p.1 p.2 : Config d L (n + 2)) 1 = p.2 0 := by
      rw [show (1 : Fin (n + 2)) = Fin.succ 0 from rfl, Fin.cons_succ]
    have e5 : potF W 0 (Fin.cons p.1 p.2 : Config d L (n + 2)) = W.periodic L (p.2 0 - p.1) := by
      rw [potF, Fin.cons_zero, Fin.cons_succ, ← A.periodic_neg, neg_sub]
    simp only [hF]
    rw [hp.1, hp.2.1, hp.2.2, e1, e2, e3, e4, e5, Fin.cons_zero, map_mul, map_mul, map_mul]
    ring
  have h3 : ∀ᵐ z : Torus d L, ∫ Y : Config d L (n + 1), F (Fin.cons z Y) =
      conj (u z) * w z * ⟪Φ, contr (wz W z f) Ψ⟫_ℂ := by
    filter_upwards [Measure.ae_ae_of_ae_prod h2] with z hz
    rw [integral_congr_ae hz, integral_const_mul, contr, ContinuousLinearMap.adjoint_inner_right,
      L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ins_ae 0 (wz W z f) Φ,
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n + 1) =>
        (volume : Measure (Torus d L))) 0).ae (wz_ae W z f)] with Y h4 h5
    rw [h4, RCLike.inner_apply', show (wz W z f) (Y 0) = _ from h5, map_mul, map_mul, map_mul,
      Complex.conj_ofReal]
    ring
  refine ⟨hi2.integral_prod_left.congr h3, ?_⟩
  rw [h1]
  exact (integral_congr_ae h3).symm

end NYMomentum.E

end
