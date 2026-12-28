module

public import NYMomentum.Defs.LetterOp
public import NYMomentum.Lib.B.CAR
public import NYMomentum.Lib.E.Rep
public import NYMomentum.Lib.Shared.LimitState
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Smeared fields with arguments in `L²(ℝ^d)`

A function on `ℝ^d` is restricted to the centred cube and translated on the torus. The field with
this argument depends antilinearly on the function and continuously on the translation.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- `a(f + g) = a(f) + a(g)`. -/
theorem annihilation_add (f g : H1 d L) :
    annihilation (f + g) = annihilation f + annihilation g := by
  ext1 Ψ
  refine lp.ext (funext fun n => ?_)
  change annihilation (f + g) Ψ n = annihilation f Ψ n + annihilation g Ψ n
  rw [annihilation_apply, annihilation_apply, annihilation_apply]
  refine Subtype.ext ?_
  rw [Submodule.coe_add, coe_annS, coe_annS, coe_annS, ← smul_add]
  congr 1
  simp only [contr, ins, map_add, ContinuousLinearMap.comp_add]
  rfl

/-- `a(c f) = conj c · a(f)`. -/
theorem annihilation_smul (c : ℂ) (f : H1 d L) :
    annihilation (c • f) = conj c • annihilation f := by
  ext1 Ψ
  refine lp.ext (funext fun n => ?_)
  change annihilation (c • f) Ψ n = conj c • annihilation f Ψ n
  rw [annihilation_apply, annihilation_apply]
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, coe_annS, coe_annS, smul_comm]
  congr 1
  simp only [contr, ins, map_smul, ContinuousLinearMap.comp_smul, map_smulₛₗ]
  rfl

/-- The annihilation operators as a bounded antilinear map. -/
def annL (d : ℕ) (L : ℝ) [Fact (0 < L)] : H1 d L →L⋆[ℂ] (Fock d L →L[ℂ] Fock d L) :=
  LinearMap.mkContinuous
    { toFun := annihilation
      map_add' := annihilation_add
      map_smul' := annihilation_smul } 1 fun f => by
        rw [one_mul]; exact norm_annihilation_le f

/-- `annL` applied. -/
theorem annL_apply (f : H1 d L) : annL d L f = annihilation f := rfl

/-- Restriction to the centred cube, read on the torus. -/
def resLp (d : ℕ) (L : ℝ) [Fact (0 < L)] : OneP d →L[ℂ] H1 d L :=
  (Lp.compMeasurePreservingₗᵢ ℂ rep (measurePreserving_rep (d := d) (L := L))).toContinuousLinearMap
    ∘L LpToLpRestrictCLM (Space d) ℂ ℂ volume 2 (cube d L)

/-- Translation by `y` on the torus: `f(x - y)`. -/
def trn (y : Torus d L) : H1 d L →ₗᵢ[ℂ] H1 d L :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x - y) (measurePreserving_sub_right volume y)

/-- Pointwise formula for the restriction. -/
theorem resLp_ae (f : OneP d) : (resLp d L f : Torus d L → ℂ) =ᵐ[volume] fun x => f (rep x) := by
  refine (Lp.coeFn_compMeasurePreserving _ measurePreserving_rep).trans ?_
  exact measurePreserving_rep.quasiMeasurePreserving.ae
    (LpToLpRestrictCLM_coeFn ℂ (cube d L) f)

/-- Pointwise formula for the translation. -/
theorem trn_ae (y : Torus d L) (f : H1 d L) :
    (trn y f : Torus d L → ℂ) =ᵐ[volume] fun x => f (x - y) :=
  Lp.coeFn_compMeasurePreserving _ _

/-- The restriction does not increase the norm. -/
theorem norm_resLp_le (f : OneP d) : ‖resLp d L f‖ ≤ ‖f‖ := by
  refine (LinearIsometry.norm_map (Lp.compMeasurePreservingₗᵢ ℂ rep
    (measurePreserving_rep (d := d) (L := L))) _).trans_le ?_
  exact norm_Lp_toLp_restrict_le (cube d L) f

/-- Translations on the torus act continuously on `L²`. -/
theorem continuous_trn (f : H1 d L) : Continuous fun y : Torus d L => trn y f := by
  have hg : Continuous fun y : Torus d L => (⟨fun x => x - y, by fun_prop⟩ : C(Torus d L, Torus d L)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous fun p : Torus d L × Torus d L => p.2 - p.1
      fun_prop)
  exact Continuous.compMeasurePreservingLp (continuous_const (y := f)) hg
    (fun y => measurePreserving_sub_right volume y) (by norm_num)

/-- A boxed function as a translated restriction. -/
theorem toLp_box (f : Cc d) (y : Torus d L) :
    (f.memLp_box L y).toLp = trn y (resLp d L (ccLp f)) := by
  refine Lp.ext ?_
  have h1 : ∀ᵐ x : Torus d L, ccLp f (rep x) = f.1 (rep x) := by
    have := (measurePreserving_rep (d := d) (L := L)).quasiMeasurePreserving.ae
      (ae_restrict_of_ae (s := cube d L)
        (MemLp.coeFn_toLp (f.2.1.memLp_of_hasCompactSupport (μ := volume) (p := 2) f.2.2)))
    exact this
  have h2 := (measurePreserving_sub_right (volume : Measure (Torus d L)) y).quasiMeasurePreserving.ae
    (h1.and (resLp_ae (L := L) (ccLp f)))
  filter_upwards [MemLp.coeFn_toLp (f.memLp_box L y), trn_ae y (resLp d L (ccLp f)), h2]
    with x hx hx' hx''
  rw [hx, hx', hx''.2, hx''.1]
  rfl

/-- The field with argument `f ∈ L²(ℝ^d)` translated by `y`. -/
def fld (L : ℝ) [Fact (0 < L)] (y : Torus d L) (f : OneP d) : Fock d L →L[ℂ] Fock d L :=
  annihilation (trn y (resLp d L f))

/-- `‖a(f^y)‖ ≤ ‖f‖`. -/
theorem norm_fld_le (y : Torus d L) (f : OneP d) : ‖fld L y f‖ ≤ ‖f‖ :=
  (norm_annihilation_le _).trans ((LinearIsometry.norm_map _ _).trans_le (norm_resLp_le f))

/-- `fld` is additive. -/
theorem fld_add (y : Torus d L) (f g : OneP d) : fld L y (f + g) = fld L y f + fld L y g := by
  rw [fld, map_add, map_add, annihilation_add]; rfl

/-- `fld` is antilinear. -/
theorem fld_smul (y : Torus d L) (c : ℂ) (f : OneP d) : fld L y (c • f) = conj c • fld L y f := by
  rw [fld, map_smul, map_smul, annihilation_smul]; rfl

/-- `fld` is compatible with differences. -/
theorem fld_sub (y : Torus d L) (f g : OneP d) : fld L y (f - g) = fld L y f - fld L y g := by
  rw [sub_eq_add_neg, fld_add, ← neg_one_smul ℂ g, fld_smul]
  simp [sub_eq_add_neg]

/-- The field depends continuously on the translation, in operator norm. -/
theorem continuous_fld (f : OneP d) : Continuous fun y : Torus d L => fld L y f :=
  (annL d L).continuous.comp (continuous_trn _)

/-- A letter with argument in `L²(ℝ^d)`. -/
def lett (L : ℝ) [Fact (0 < L)] (y : Torus d L) (l : Bool × OneP d) : Fock d L →L[ℂ] Fock d L :=
  if l.1 then (fld L y l.2).adjoint else fld L y l.2

/-- `letterOp` in terms of `fld`. -/
theorem letterOp_eq (y : Torus d L) (l : Bool × Cc d) :
    letterOp L y l = lett L y (l.1, ccLp l.2) := by
  rw [letterOp, lett, fld, toLp_box]

/-- Letters are bounded by the norm of the argument. -/
theorem norm_lett_le (y : Torus d L) (l : Bool × OneP d) : ‖lett L y l‖ ≤ ‖l.2‖ := by
  rw [lett]
  split_ifs
  · rw [LinearIsometryEquiv.norm_map]; exact norm_fld_le y _
  · exact norm_fld_le y _

/-- Letters depend continuously on the translation. -/
theorem continuous_lett (l : Bool × OneP d) : Continuous fun y : Torus d L => lett L y l := by
  rcases l with ⟨b, f⟩
  cases b
  · exact continuous_fld f
  · exact (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Fock d L) (F := Fock d L)).continuous.comp
      (continuous_fld f)

/-- The difference of two letters of the same kind. -/
theorem norm_lett_sub_le (y : Torus d L) (b : Bool) (f g : OneP d) :
    ‖lett L y (b, f) - lett L y (b, g)‖ ≤ ‖f - g‖ := by
  cases b
  · simpa [lett, ← fld_sub] using norm_fld_le y (f - g)
  · simp only [lett, ite_true, ← map_sub, ← fld_sub]
    rw [LinearIsometryEquiv.norm_map]; exact norm_fld_le y _

/-- `{a(f^y), a(g^y)*} = ⟪f, g⟫` on the cube. -/
theorem fld_car (y : Torus d L) (f g : OneP d) :
    fld L y f ∘L (fld L y g).adjoint + (fld L y g).adjoint ∘L fld L y f =
      ⟪resLp d L f, resLp d L g⟫_ℂ • ContinuousLinearMap.id ℂ (Fock d L) := by
  rw [fld, fld, car, LinearIsometry.inner_map_map]

/-- `{a(f^y), a(g^y)} = 0`. -/
theorem fld_car_ann (y : Torus d L) (f g : OneP d) :
    fld L y f ∘L fld L y g + fld L y g ∘L fld L y f = 0 := car_ann _ _

end NYMomentum.E

end
