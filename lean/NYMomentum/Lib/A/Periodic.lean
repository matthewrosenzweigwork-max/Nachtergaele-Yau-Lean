module

public import NYMomentum.Defs.InteractionPeriodic
public import TauCeti.Analysis.Fourier.Torus.Periodization

/-!
# Continuity and symmetry of the periodized interaction

`W_L(x) = ∑_{k ∈ ℤ^d} W(x + L k)` is a locally finite sum of continuous functions, hence it is
continuous on the torus.
-/

open MeasureTheory Filter Topology

public section

namespace NYMomentum.A

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- An interaction has compact support. -/
theorem hasCompactSupport_interaction (W : Interaction d R) : HasCompactSupport W.toFun :=
  (isCompact_closedBall (0 : Space d) R).of_isClosed_subset (isClosed_tsupport _) W.support'

/-- Near each point only finitely many translates `W(x + L k)` are nonzero. -/
theorem exists_finset_eventually_translate_eq_zero (W : Interaction d R) (x₀ : Fin d → ℝ) :
    ∃ s : Finset (Mode d), ∀ᶠ x in 𝓝 x₀, ∀ k ∉ s,
      W.toFun (WithLp.toLp 2 x + WithLp.toLp 2 fun i => L * (k i : ℝ)) = 0 := by
  have hL : L ≠ 0 := (Fact.out : 0 < L).ne'
  let e : (Fin d → ℝ) ≃ₜ Space d :=
    (Homeomorph.smulOfNeZero L hL).trans (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph
  have hf : HasCompactSupport fun y : Fin d → ℝ => (W.toFun (e y) : ℂ) :=
    ((hasCompactSupport_interaction W).comp_homeomorph e).comp_left Complex.ofReal_zero
  obtain ⟨s, hs⟩ := hf.exists_finset_eventually_comp_add_eq_zero (L⁻¹ • x₀)
  have hc : Tendsto (fun x : Fin d → ℝ => L⁻¹ • x) (𝓝 x₀) (𝓝 (L⁻¹ • x₀)) :=
    (continuous_const_smul _).continuousAt
  refine ⟨s, (hc.eventually hs).mono fun x hx k hk => ?_⟩
  have h := Complex.ofReal_eq_zero.1 (hx k hk)
  rw [← h]
  congr 1
  ext i
  simp [e, hL]

/-- The lift of the periodized interaction to `ℝ^d`. -/
theorem periodic_coe (W : Interaction d R) (x : Fin d → ℝ) :
    W.periodic L (fun i => (x i : AddCircle L)) =
      ∑' k : Mode d, W.toFun (WithLp.toLp 2 x + WithLp.toLp 2 fun i => L * (k i : ℝ)) := by
  have h : ∀ i, ∃ m : ℤ,
      ((AddCircle.equivIco L (-(L / 2)) (x i : AddCircle L) : ℝ)) = x i + L * m := fun i => by
    have := AddCircle.coe_equivIco (p := L) (a := -(L / 2)) (y := (x i : AddCircle L))
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 this)
    exact ⟨m, by rw [zsmul_eq_mul] at hm; linarith⟩
  choose m hm using h
  rw [Interaction.periodic, ← (Equiv.subRight m).tsum_eq]
  refine tsum_congr fun k => congrArg W.toFun ?_
  ext i
  simp only [rep, PiLp.add_apply, hm, Equiv.subRight_apply, Pi.sub_apply, Int.cast_sub]
  ring

omit [Fact (0 < L)] in
/-- The projection `ℝ^d → (ℝ / L ℤ)^d` is an open quotient map. -/
theorem isOpenQuotientMap_coe_torus :
    IsOpenQuotientMap fun (x : Fin d → ℝ) (i : Fin d) => (x i : AddCircle L) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

/-- The periodized interaction is continuous on the torus. -/
theorem continuous_periodic (W : Interaction d R) : Continuous (W.periodic L) := by
  rw [← (isOpenQuotientMap_coe_torus (d := d) (L := L)).isQuotientMap.continuous_iff.symm]
  rw [show W.periodic L ∘ (fun (x : Fin d → ℝ) (i : Fin d) => (x i : AddCircle L)) = fun x =>
    ∑' k : Mode d, W.toFun (WithLp.toLp 2 x + WithLp.toLp 2 fun i => L * (k i : ℝ)) from
    funext fun x => periodic_coe W x]
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨s, hs⟩ := exists_finset_eventually_translate_eq_zero (L := L) W x₀
  refine ContinuousAt.congr (f := fun x => ∑ k ∈ s,
    W.toFun (WithLp.toLp 2 x + WithLp.toLp 2 fun i => L * (k i : ℝ))) ?_
    (hs.mono fun x hx => (tsum_eq_sum hx).symm)
  exact (continuous_finsetSum s fun k _ => W.continuous'.comp
    ((PiLp.continuous_toLp 2 _).add continuous_const)).continuousAt

/-- The periodized interaction is even. -/
theorem periodic_neg (W : Interaction d R) (x : Torus d L) :
    W.periodic L (-x) = W.periodic L x := by
  obtain ⟨x, rfl⟩ := (isOpenQuotientMap_coe_torus (d := d) (L := L)).surjective x
  have h : (-fun i => (x i : AddCircle L)) = fun i => ((-x) i : AddCircle L) := by
    funext i; simp
  rw [h, periodic_coe, periodic_coe, ← (Equiv.neg _).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [← W.even']
  congr 1
  ext i
  simp [add_comm]

end NYMomentum.A

end
