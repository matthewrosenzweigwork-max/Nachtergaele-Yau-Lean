module

public import NYMomentum.Lib.E.AvgState
public import NYMomentum.Lib.E.GNSAverage
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Hilbert space of a limit state

As the tori exhaust `ℝ^d`, the inner products of the restrictions converge. Hence the limit of the
averaged word functionals of a sequence of density matrices is represented on a Hilbert space by
operators satisfying the canonical anticommutation relations.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate ComplexOrder

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The centred cube is measurable. -/
theorem measurableSet_cube (d : ℕ) (L : ℝ) : MeasurableSet (cube d L) := by
  have : cube d L = ⋂ i : Fin d, (fun x : Space d => x.ofLp i) ⁻¹' Set.Ico (-(L / 2)) (L / 2) := by
    ext x; simp [cube]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

omit [Fact (0 < L)] in
/-- Points of small norm lie in the cube. -/
theorem mem_cube_of_norm_lt {x : Space d} (h : ‖x‖ < L / 2) : x ∈ cube d L := by
  intro i
  have h1 : |x.ofLp i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have h2 := abs_le.1 h1
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- The inner product of two restrictions is an integral over the cube. -/
theorem inner_resLp (f g : OneP d) :
    ⟪resLp d L f, resLp d L g⟫_ℂ = ∫ x in cube d L, ⟪f x, g x⟫_ℂ := by
  have h : ⟪resLp d L f, resLp d L g⟫_ℂ =
      ⟪LpToLpRestrictCLM (Space d) ℂ ℂ volume 2 (cube d L) f,
        LpToLpRestrictCLM (Space d) ℂ ℂ volume 2 (cube d L) g⟫_ℂ := by
    let J : Lp ℂ 2 ((volume : Measure (Space d)).restrict (cube d L)) →ₗᵢ[ℂ] H1 d L :=
      Lp.compMeasurePreservingₗᵢ ℂ rep (measurePreserving_rep (d := d) (L := L))
    exact J.inner_map_map _ _
  rw [h, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (cube d L) f, LpToLpRestrictCLM_coeFn ℂ (cube d L) g]
    with x hf hg
  rw [hf, hg]

/-- The cubes exhaust `ℝ^d`. -/
theorem aecover_cube {Ls : ℕ → ℝ} (hL : Tendsto Ls atTop atTop) :
    AECover (volume : Measure (Space d)) atTop fun j => cube d (Ls j) where
  ae_eventually_mem := ae_of_all _ fun x => by
    filter_upwards [hL.eventually_gt_atTop (2 * ‖x‖)] with j hj
    exact mem_cube_of_norm_lt (by linarith)
  measurableSet j := measurableSet_cube d (Ls j)

/-- The inner products of the restrictions converge. -/
theorem tendsto_inner_resLp {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)] (hL : Tendsto Ls atTop atTop)
    (f g : OneP d) : Tendsto (fun j => ⟪resLp d (Ls j) f, resLp d (Ls j) g⟫_ℂ) atTop
      (𝓝 ⟪f, g⟫_ℂ) := by
  simp only [inner_resLp]
  rw [L2.inner_def]
  exact (aecover_cube hL).integral_tendsto_of_countably_generated (L2.integrable_inner f g)

/-- **The Hilbert space of a limit of averaged word functionals.** -/
theorem exists_limit_space (hd : 1 ≤ d) {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)]
    (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j)) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) {θ : Word d → ℂ}
    (hθ : ∀ w, Tendsto (fun j => (Γ j).avgWord w) U (𝓝 (θ w))) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (Ω : H) (a : OneP d →ₗ⋆[ℂ] (H →L[ℂ] H)), ‖Ω‖ = 1 ∧
      (∀ f g, a f ∘L (a g).adjoint + (a g).adjoint ∘L a f =
        ⟪f, g⟫_ℂ • ContinuousLinearMap.id ℂ H) ∧
      (∀ f g, a f ∘L a g + a g ∘L a f = 0) ∧
      ∀ w : Word d, θ w =
        ⟪Ω, (w.map fun l => if l.1 then (a (ccLp l.2)).adjoint else a (ccLp l.2)).prod Ω⟫_ℂ := by
  have hN : ∀ j, Nontrivial (Fock d (Ls j)) := fun j => nontrivial_fock hd
  have hp : ∀ j (x : Op d (Ls j)), 0 ≤ st (Γ j) (star x * x) := fun j x => by
    have h := trS_star_mul_self (Γ j).op (Γ j).pos (Γ j).trace_one x
    exact Complex.nonneg_iff.2 ⟨h.1, h.2.symm⟩
  obtain ⟨H, i1, i2, i3, Ω, a, hΩ, h2, h3, h4⟩ := exists_gns_average
    (X := fun j => Torus d (Ls j)) (fun j => nvol d (Ls j)) (𝔅 := fun j => Op d (Ls j)) U
    (fun j => st (Γ j)) (fun j => trS_one _ _ _) hp (fun j => norm_st_le (Γ j))
    (fun j => fld (Ls j)) (fun j => continuous_fld) (fun j => fld_add) (fun j => fld_smul)
    (fun j => norm_fld_le) (fun j f g => ⟪resLp d (Ls j) f, resLp d (Ls j) g⟫_ℂ)
    (fun j y f g => fld_car y f g) (fun f g => (tendsto_inner_resLp hL f g).mono_left hU)
    (fun j y f g => fld_car_ann y f g)
  refine ⟨H, i1, i2, i3, Ω, a, hΩ, h2, h3, fun w => ?_⟩
  refine tendsto_nhds_unique (hθ w) ?_
  have h5 := h4 (w.map fun l => (l.1, ccLp l.2))
  rw [List.map_map] at h5
  refine h5.congr fun j => ?_
  rw [avgWord_eq]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change st (Γ j) _ = st (Γ j) _
  rw [prod_letterOp_eq]
  rfl

end NYMomentum.E

end
