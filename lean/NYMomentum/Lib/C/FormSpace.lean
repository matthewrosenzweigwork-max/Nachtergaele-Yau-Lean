module

public import NYMomentum.Defs.LocalK
public import NYMomentum.Lib.C.FormClosed
public import NYMomentum.Lib.C.SectorCoeff
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The `H¹` space of the sector and the operator of the local form

`H1 d L n` is the space of pairs `(ψ, P ψ)`, `ψ` in the sector, with the norm
`‖ψ‖² + ∑ ‖P_{j,i} ψ‖²`. It is complete, `localForm` is a bounded Hermitian form on it which is
coercive after a shift, and the inclusion into the sector has dense range. The first representation
theorem gives a self-adjoint operator, whose graph is `localGraph`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- The ambient Hilbert space of pairs of a vector and a vector field. -/
abbrev Pairs (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) :=
  WithLp 2 (sector d L n × PiLp 2 fun _ : Fin n × Fin d => L2 d L n)

/-- The vector field of a pair. -/
def fieldOf (u : Pairs d L n) : Fin n → Fin d → L2 d L n := fun j i => u.snd.ofLp (j, i)

/-- `H¹` of the sector: the pairs `(ψ, P ψ)`. -/
def H1 (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) : Submodule ℂ (Pairs d L n) where
  carrier := {u | IsMomentum (u.fst : L2 d L n) (fieldOf u)}
  add_mem' hu hv := isMomentum_add hu hv
  zero_mem' := isMomentum_zero
  smul_mem' c _ hu := isMomentum_smul c hu

theorem mem_H1 {u : Pairs d L n} : u ∈ H1 d L n ↔ IsMomentum (u.fst : L2 d L n) (fieldOf u) :=
  Iff.rfl

theorem continuous_fieldOf (j : Fin n) (i : Fin d) :
    Continuous fun u : Pairs d L n => fieldOf u j i := by
  unfold fieldOf; fun_prop

theorem isClosed_H1 : IsClosed (H1 d L n : Set (Pairs d L n)) := by
  refine IsSeqClosed.isClosed fun u u₀ hu h => ?_
  refine isMomentum_of_tendsto (f := fun k => ((u k).fst : L2 d L n)) (D := fun k => fieldOf (u k)) hu
    ?_ fun j i => ((continuous_fieldOf j i).tendsto _).comp h
  have : Continuous fun u : Pairs d L n => (u.fst : L2 d L n) := by fun_prop
  exact (this.tendsto _).comp h

/-- `H¹` of the sector as a Hilbert space with its own instances. -/
def HOne (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) : Type := H1 d L n

instance : NormedAddCommGroup (HOne d L n) :=
  Submodule.normedAddCommGroup (𝕜 := ℂ) (E := Pairs d L n) (H1 d L n)
instance : InnerProductSpace ℂ (HOne d L n) :=
  (Submodule.innerProductSpace (𝕜 := ℂ) (E := Pairs d L n) (H1 d L n) :
    InnerProductSpace ℂ (H1 d L n))
instance : CompleteSpace (HOne d L n) := (isClosed_H1 (d := d) (L := L) (n := n)).completeSpace_coe

/-- The isometric embedding of `H¹` into the space of pairs. -/
def valH1 (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) : HOne d L n →ₗᵢ[ℂ] Pairs d L n where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- The inclusion of `H¹` into the sector. -/
def inclH1 (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) : HOne d L n →L[ℂ] sector d L n :=
  (WithLp.fstL 2 ℂ _ _) ∘L (valH1 d L n).toContinuousLinearMap

/-- The momentum `P_{j,i}` as a bounded operator from `H¹` to `L²`. -/
def momH1 (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) (j : Fin n) (i : Fin d) :
    HOne d L n →L[ℂ] L2 d L n :=
  (PiLp.proj 2 (fun _ : Fin n × Fin d => L2 d L n) (j, i)) ∘L (WithLp.sndL 2 ℂ _ _) ∘L
    (valH1 d L n).toContinuousLinearMap

/-- An element of `H¹` from a pair in the closed subspace. -/
def mkHOne (u : Pairs d L n) (h : u ∈ H1 d L n) : HOne d L n := (⟨u, h⟩ : H1 d L n)

theorem val_mkHOne (u : Pairs d L n) (h : u ∈ H1 d L n) : valH1 d L n (mkHOne u h) = u := rfl

theorem inclH1_apply (u : HOne d L n) : inclH1 d L n u = WithLp.fst (valH1 d L n u) := rfl

theorem momH1_apply (u : HOne d L n) (j : Fin n) (i : Fin d) :
    momH1 d L n j i u = (WithLp.snd (valH1 d L n u)).ofLp (j, i) := by
  rw [momH1, ContinuousLinearMap.comp_apply, PiLp.proj_apply]; rfl

theorem isMomentum_momH1 (u : HOne d L n) :
    IsMomentum (inclH1 d L n u : L2 d L n) fun j i => momH1 d L n j i u := by
  simp only [momH1_apply, inclH1_apply]; exact Subtype.property u

theorem norm_sq_HOne (u : HOne d L n) :
    ‖u‖ ^ 2 = ‖(inclH1 d L n u : L2 d L n)‖ ^ 2 + ∑ j, ∑ i, ‖momH1 d L n j i u‖ ^ 2 := by
  rw [← (valH1 d L n).norm_map u, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fintype.sum_prod_type]
  simp only [momH1_apply, inclH1_apply, Submodule.norm_coe]

theorem norm_inclH1_le (u : HOne d L n) : ‖(inclH1 d L n u : L2 d L n)‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_HOne]
  exact le_add_of_nonneg_right (by positivity)

theorem norm_momH1_le (u : HOne d L n) (j : Fin n) (i : Fin d) :
    ‖momH1 d L n j i u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_HOne]
  exact ((Finset.single_le_sum (f := fun i => ‖momH1 d L n j i u‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun j => ∑ i, ‖momH1 d L n j i u‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))).trans
    (le_add_of_nonneg_left (sq_nonneg _))

/-- Every sector vector with a momentum comes from `H¹`. -/
theorem exists_HOne (ψ : sector d L n) (D : Fin n → Fin d → L2 d L n)
    (h : IsMomentum (ψ : L2 d L n) D) :
    ∃ u : HOne d L n, inclH1 d L n u = ψ ∧ (fun j i => momH1 d L n j i u) = D := by
  have hm : (WithLp.toLp 2 (ψ, WithLp.toLp 2 fun p => D p.1 p.2) : Pairs d L n) ∈ H1 d L n := h
  refine ⟨mkHOne _ hm, ?_, ?_⟩
  · rw [inclH1_apply, val_mkHOne]; rfl
  · funext j i; rw [momH1_apply, val_mkHOne]; rfl

theorem inclH1_injective : Function.Injective (inclH1 d L n) := by
  intro u v h
  have hu := isMomentum_momH1 u
  have hv := isMomentum_momH1 v
  rw [← h] at hv
  have h2 := isMomentum_unique hu hv
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_HOne]
  simp only [map_sub, h, sub_self, congrFun (congrFun h2 _) _]
  simp

theorem denseRange_inclH1 : DenseRange (inclH1 d L n) := by
  have h : (LinearMap.range (inclH1 d L n).toLinearMap)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun g hg => Subtype.ext ?_
    refine eq_zero_of_orthogonal g.2 fun f hf ⟨D, hD⟩ => ?_
    obtain ⟨u, hu, -⟩ := exists_HOne ⟨f, hf⟩ D hD
    exact hg (⟨f, hf⟩ : sector d L n) ⟨u, hu⟩
  rw [← Submodule.topologicalClosure_eq_top_iff] at h
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 h

end NYMomentum.C

end
