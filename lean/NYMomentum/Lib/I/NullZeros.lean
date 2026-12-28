module

public import NYMomentum.Lib.G.Analytic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Zero sets of real analytic functions

A real analytic function on `ℝ^d` which does not vanish identically is nonzero almost everywhere.
-/

open MeasureTheory Filter Topology

public section

namespace NYMomentum.I

/-- One variable. -/
theorem ae_ne_zero_one {f : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ) {t₀ : ℝ} (h : f t₀ ≠ 0) :
    ∀ᵐ t, f t ≠ 0 := by
  have h1 : f ⁻¹' {0}ᶜ ∈ codiscrete ℝ := hf.preimage_zero_mem_codiscrete h
  have h2 := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ h1
  rw [Measure.restrict_univ] at h2
  filter_upwards [h2] with t ht
  exact ht

/-- Several variables. -/
theorem ae_ne_zero (d : ℕ) {f : (Fin d → ℝ) → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ)
    {x₀ : Fin d → ℝ} (h : f x₀ ≠ 0) : ∀ᵐ x, f x ≠ 0 := by
  induction d with
  | zero => exact .of_forall fun x => by rwa [Subsingleton.elim x x₀]
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    let c : ℝ × (Fin d → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
      ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ))
        fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ)))
    have hc (p : ℝ × (Fin d → ℝ)) : c p = Fin.cons p.1 p.2 := by
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    have hce (x : Fin (d + 1) → ℝ) : c (e x) = x := by
      rw [hc]
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    have hg : AnalyticOnNhd ℝ (f ∘ c) Set.univ :=
      hf.comp (c.analyticOnNhd _) (Set.mapsTo_univ _ _)
    have hg1 (t : ℝ) : AnalyticOnNhd ℝ (fun y => (f ∘ c) (t, y)) Set.univ :=
      hg.comp (g := f ∘ c) (f := fun y : Fin d → ℝ => (t, y))
        (fun y _ => analyticAt_const.prod analyticAt_id) (Set.mapsTo_univ _ _)
    have hg2 (y : Fin d → ℝ) : AnalyticOnNhd ℝ (fun t => (f ∘ c) (t, y)) Set.univ :=
      hg.comp (g := f ∘ c) (f := fun t : ℝ => (t, y))
        (fun y _ => analyticAt_id.prod analyticAt_const) (Set.mapsTo_univ _ _)
    have h1 : ∀ᵐ y, (f ∘ c) ((e x₀).1, y) ≠ 0 :=
      ih (hg1 _) (x₀ := (e x₀).2) (by change f (c (e x₀)) ≠ 0; rwa [hce])
    have hm : MeasurableSet {p : ℝ × (Fin d → ℝ) | (f ∘ c) p ≠ 0} :=
      (isOpen_ne_fun (continuousOn_univ.1 hg.continuousOn) continuous_const).measurableSet
    have h2 : ∀ᵐ p : ℝ × (Fin d → ℝ), (f ∘ c) p ≠ 0 := by
      rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hm]
      rw [Measure.ae_ae_comm hm]
      filter_upwards [h1] with y hy
      exact ae_ne_zero_one (hg2 y) hy
    filter_upwards [he.quasiMeasurePreserving.ae h2] with x hx
    change f (c (e x)) ≠ 0 at hx
    rwa [hce] at hx

/-- Analytic functions of one particle are nonzero almost everywhere. -/
theorem an_ae_ne_zero {d : ℕ} {L : ℝ} [Fact (0 < L)] {E : Config d L 1 → ℂ} (hE : IsAnalytic E)
    (h0 : E ≠ 0) : ∀ᵐ X, E X ≠ 0 := by
  obtain ⟨X₀, hX₀⟩ : ∃ X, E X ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (funext h)
  obtain ⟨x₀, rfl⟩ := (D.isOpenQuotientMap_cover d L 1).surjective X₀
  have hc : Continuous E := G.an_continuous hE
  let c : (Fin d → ℝ) →L[ℝ] (Fin 1 → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
  have h1 : ∀ᵐ x : Fin d → ℝ, (lift E ∘ c) x ≠ 0 := by
    refine ae_ne_zero d (hE.comp (c.analyticOnNhd _) (Set.mapsTo_univ _ _)) (x₀ := x₀ 0) ?_
    have : c (x₀ 0) = x₀ := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    change lift E (c (x₀ 0)) ≠ 0
    rw [this]; exact hX₀
  have h2 : ∀ᵐ x : Fin 1 → Fin d → ℝ, lift E x ≠ 0 := by
    filter_upwards [(volume_preserving_funUnique (Fin 1) (Fin d → ℝ)).quasiMeasurePreserving.ae h1]
      with x hx
    have : c (MeasurableEquiv.funUnique (Fin 1) (Fin d → ℝ) x) = x := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    change lift E (c _) ≠ 0 at hx
    rwa [this] at hx
  have h3 := (D.measurePreserving_cover (d := d) (L := L) (n := 1))
  have hm : MeasurableSet {X : Config d L 1 | E X ≠ 0} :=
    (isOpen_ne_fun hc continuous_const).measurableSet
  rw [← h3.map_eq, ae_map_iff h3.aemeasurable hm]
  exact ae_restrict_of_ae h2

end NYMomentum.I

end
