module

public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Torus
public import TauCeti.MeasureTheory.Function.Lp.Product
public import TauCeti.Analysis.InnerProductSpace.L2.Product
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Inserting and removing one variable

`ins j f φ (X) = f(X_j) φ(X without X_j)` as a bounded operator `L²(Λⁿ) → L²(Λⁿ⁺¹)`, and its
adjoint for `j = 0`, the contraction `contr f Ψ (X) = ∫ conj f(x) Ψ(x, X) dx`. The main results are
the two contraction rules `contr_ins_zero` and `contr_ins_succ`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- One-particle space `L²(Λ)`. -/
abbrev H1 (d : ℕ) (L : ℝ) [Fact (0 < L)] := Lp ℂ 2 (volume : Measure (Torus d L))

/-- Splitting off the `j`-th particle preserves the measure. -/
theorem measurePreserving_slot (j : Fin (n + 1)) :
    MeasurePreserving (fun X : Config d L (n + 1) => (X j, (X ∘ j.succAbove : Config d L n)))
      volume ((volume : Measure (Torus d L)).prod volume) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Torus d L) j

/-- Adding a particle in front preserves the measure. -/
theorem measurePreserving_cons :
    MeasurePreserving (fun z : Torus d L × Config d L n => (Fin.cons z.1 z.2 : Config d L (n + 1)))
      ((volume : Measure (Torus d L)).prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Torus d L) 0).symm
  convert h using 1
  funext z
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

omit [Fact (0 < L)] in
/-- Adding a particle in front is a measurable embedding. -/
theorem measurableEmbedding_cons :
    MeasurableEmbedding
      (fun z : Torus d L × Config d L n => (Fin.cons z.1 z.2 : Config d L (n + 1))) := by
  have h := (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n + 1) => Torus d L) 0).symm.measurableEmbedding
  convert h using 1
  funext z
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- An almost sure property of `n+1` particles holds for almost every choice of the last `n` and
then almost every choice of the first. -/
theorem ae_cons {p : Config d L (n + 1) → Prop} (h : ∀ᵐ Y, p Y) :
    ∀ᵐ X : Config d L n, ∀ᵐ x : Torus d L, p (Fin.cons x X) := by
  have h1 := measurePreserving_cons.quasiMeasurePreserving.ae h
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (Config d L n)))
    (ν := (volume : Measure (Torus d L)))).quasiMeasurePreserving.ae h1
  exact Measure.ae_ae_of_ae_prod h2

/-- An almost sure property of `n` particles holds after forgetting the `j`-th of `n+1`. -/
theorem ae_removeNth (j : Fin (n + 1)) {p : Config d L n → Prop} (h : ∀ᵐ Y, p Y) :
    ∀ᵐ X : Config d L (n + 1), p (X ∘ j.succAbove) :=
  (Measure.quasiMeasurePreserving_snd.comp
    (measurePreserving_slot (d := d) (L := L) j).quasiMeasurePreserving).ae h

/-- `ins j f φ (X) = f(X_j) φ(X without X_j)`. -/
def ins (j : Fin (n + 1)) (f : H1 d L) : L2 d L n →L[ℂ] L2 d L (n + 1) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_slot (d := d) (L := L) j)).toContinuousLinearMap
    ∘L Lp.prodMulL ℂ f

/-- `ins` as a pulled back elementary tensor. -/
theorem ins_apply (j : Fin (n + 1)) (f : H1 d L) (φ : L2 d L n) :
    ins j f φ = Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_slot (d := d) (L := L) j)
      (Lp.prodMul f φ) := by
  rw [ins, ContinuousLinearMap.comp_apply, Lp.prodMulL_apply]
  rfl

/-- Pointwise formula for `ins`. -/
theorem ins_ae (j : Fin (n + 1)) (f : H1 d L) (φ : L2 d L n) :
    (ins j f φ : Config d L (n + 1) → ℂ) =ᵐ[volume] fun X => f (X j) * φ (X ∘ j.succAbove) := by
  rw [ins_apply]
  refine (Lp.coeFn_compMeasurePreserving _ (measurePreserving_slot j)).trans ?_
  exact (measurePreserving_slot (d := d) (L := L) j).quasiMeasurePreserving.ae
    (Lp.coeFn_prodMul f φ)

/-- Inserting in the same slot factorizes the scalar product. -/
theorem inner_ins (j : Fin (n + 1)) (f g : H1 d L) (φ χ : L2 d L n) :
    ⟪ins j f φ, ins j g χ⟫_ℂ = ⟪f, g⟫_ℂ * ⟪φ, χ⟫_ℂ := by
  rw [ins_apply, ins_apply, LinearIsometry.inner_map_map, Lp.inner_prodMul]

/-- Contraction of the first variable with `conj f`, the adjoint of `ins 0 f`. -/
def contr (f : H1 d L) : L2 d L (n + 1) →L[ℂ] L2 d L n := (ins 0 f).adjoint

/-- Pointwise formula for the contraction. -/
theorem contr_ae (f : H1 d L) (Ψ : L2 d L (n + 1)) :
    (contr f Ψ : Config d L n → ℂ) =ᵐ[volume]
      fun X => ∫ x, conj (f x) * Ψ (Fin.cons x X) := by
  have hF : MemLp (fun z : Torus d L × Config d L n => Ψ (Fin.cons z.1 z.2)) 2
      (volume.prod volume) :=
    (Lp.memLp Ψ).comp_measurePreserving measurePreserving_cons
  have hf : MemLp (fun z : Torus d L × Config d L n => conj (f z.1)) 2 (volume.prod volume) :=
    ((Lp.memLp f).star).comp_fst _
  have hint : Integrable (fun z : Torus d L × Config d L n =>
      conj (f z.1) * Ψ (Fin.cons z.1 z.2)) (volume.prod volume) := hf.integrable_mul hF
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable one_le_two) hint.integral_prod_right fun s hs _ => ?_
  have h1 : ∫ X in s, contr f Ψ X = ⟪indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ),
      contr f Ψ⟫_ℂ := by
    rw [L2.inner_indicatorConstLp_one]
  rw [h1, contr, ContinuousLinearMap.adjoint_inner_right, L2.inner_def,
    ← measurePreserving_cons.integral_comp measurableEmbedding_cons]
  have h2 : ∀ᵐ z : Torus d L × Config d L n ∂(volume.prod volume),
      ⟪ins 0 f (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ)) (Fin.cons z.1 z.2),
        Ψ (Fin.cons z.1 z.2)⟫_ℂ =
      (Prod.snd ⁻¹' s).indicator (fun z => conj (f z.1) * Ψ (Fin.cons z.1 z.2)) z := by
    filter_upwards [measurePreserving_cons.quasiMeasurePreserving.ae (ins_ae 0 f
      (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ))),
      Measure.quasiMeasurePreserving_snd.ae (indicatorConstLp_coeFn (p := 2) (hs := hs)
        (hμs := measure_ne_top (volume : Measure (Config d L n)) _) (c := (1 : ℂ)))] with z hz hs'
    have e : (Fin.cons z.1 z.2 : Config d L (n + 1)) ∘ Fin.succAbove 0 = z.2 := by
      funext i; simp
    rw [hz, e, hs']
    by_cases h : z.2 ∈ s
    · simp [h, Set.indicator, mul_comm]
    · simp [h, Set.indicator]
  rw [integral_congr_ae h2, integral_prod_symm _ (hint.indicator (measurable_snd hs)),
    ← integral_indicator hs]
  refine integral_congr_ae (.of_forall fun X => ?_)
  by_cases h : X ∈ s
  · simp [h, Set.indicator]
  · simp [h, Set.indicator]

/-- Contracting the inserted particle. -/
theorem contr_ins_zero (f g : H1 d L) (φ : L2 d L n) :
    contr g (ins 0 f φ) = ⟪g, f⟫_ℂ • φ := by
  refine ext_inner_left ℂ fun χ => ?_
  rw [contr, ContinuousLinearMap.adjoint_inner_right, inner_ins, inner_smul_right]

/-- Contracting another particle commutes with the insertion. -/
theorem contr_ins_succ (i : Fin (n + 1)) (f g : H1 d L) (φ : L2 d L (n + 1)) :
    contr g (ins i.succ f φ) = ins i f (contr g φ) := by
  refine Lp.ext ?_
  filter_upwards [contr_ae g (ins i.succ f φ), ins_ae i f (contr g φ),
    ae_cons (ins_ae i.succ f φ), ae_removeNth i (contr_ae g φ)] with X h1 h2 h3 h4
  rw [h1, h2, h4, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h3] with x hx
  have e : (Fin.cons x X : Config d L (n + 2)) ∘ i.succ.succAbove =
      (Fin.cons x (X ∘ i.succAbove) : Config d L (n + 1)) := by
    funext k
    cases k using Fin.cases <;> simp
  rw [hx, e, Fin.cons_succ]
  ring

end NYMomentum.B

end
