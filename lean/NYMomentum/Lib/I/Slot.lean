module

public import NYMomentum.Lib.B.OccupationFourier
public import NYMomentum.Lib.C.FormOps
public import NYMomentum.Lib.C.Momentum
public import NYMomentum.Lib.C.SectorCoeff
public import NYMomentum.Defs.IsMomentum

/-!
# Inserting a particle: Fourier coefficients, momenta and multiplication operators

For `f` on one particle and `ψ` on `n` particles, `insF j ψ f` puts `f` into the slot `j`. The
momentum in the slot `j` acts on `f`, the other momenta act on `ψ`; the same holds for the adjoints
(partial contractions) and for multiplication by functions of one position.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

theorem measurePreserving_diag :
    MeasurePreserving (fun (x : Torus d L) (_ : Fin 1) => x)
      volume (volume : Measure (Config d L 1)) :=
  (volume_preserving_funUnique (Fin 1) (Torus d L)).symm _

/-- A one-particle wave function as a function on the torus. -/
noncomputable def oneV : L2 d L 1 →L[ℂ] B.H1 d L :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_diag (d := d) (L := L))).toContinuousLinearMap

theorem oneV_ae (f : L2 d L 1) : (oneV f : Torus d L → ℂ) =ᵐ[volume] fun x => f fun _ => x :=
  Lp.coeFn_compMeasurePreserving _ measurePreserving_diag

theorem inner_oneV (f g : L2 d L 1) : ⟪oneV f, oneV g⟫_ℂ = ⟪f, g⟫_ℂ :=
  LinearIsometry.inner_map_map _ f g

theorem oneV_planeBasis (κ : Fin 1 → Mode d) : oneV (A.planeBasis d L 1 κ) = pw L (κ 0) := by
  refine Lp.ext ?_
  filter_upwards [oneV_ae (A.planeBasis d L 1 κ),
    measurePreserving_diag.quasiMeasurePreserving.ae (A.coeFn_planeBasis (L := L) κ),
    MemLp.coeFn_toLp (memLp_planeWave1 (L := L) (κ 0))] with x h1 h2 h3
  rw [h1, h2, h3, A.planeWave_eq_prod, planeWave1_eq_prod]
  simp

theorem inner_pw_oneV (k : Mode d) (f : L2 d L 1) : ⟪pw L k, oneV f⟫_ℂ = coeff f fun _ => k := by
  rw [← oneV_planeBasis (fun _ => k), inner_oneV, ← A.coeff_eq_inner]

/-- Every element of `L²(Λ)` is a one-particle wave function. -/
theorem oneV_surjective (g : B.H1 d L) : ∃ f : L2 d L 1, oneV f = g := by
  have hp : MeasurePreserving (fun X : Config d L 1 => X 0) volume volume :=
    volume_preserving_funUnique (Fin 1) (Torus d L)
  refine ⟨Lp.compMeasurePreserving _ hp g, Lp.ext ?_⟩
  filter_upwards [oneV_ae (Lp.compMeasurePreserving _ hp g),
    measurePreserving_diag.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g hp)]
    with x h1 h2
  rw [h1, h2]; rfl

/-- Every one-particle wave function is antisymmetric. -/
theorem mem_sector_one (f : L2 d L 1) : f ∈ sector d L 1 := by
  rw [C.mem_sector_iff_coeff]
  intro σ K
  have : σ = 1 := Subsingleton.elim _ _
  subst this
  simp

/-- `f ↦ f(X_j) ψ(X without X_j)`. -/
@[expose] noncomputable def insF (j : Fin (n + 1)) (ψ : L2 d L n) : L2 d L 1 →L[ℂ] L2 d L (n + 1) :=
  LinearMap.mkContinuous
    { toFun := fun f => ins j (oneV f) ψ
      map_add' := fun f g => by
        rw [map_add, ins_apply, ins_apply, ins_apply, Lp.prodMul_add_left, map_add]
      map_smul' := fun c f => by
        rw [map_smul, ins_apply, ins_apply, Lp.prodMul_smul_left, map_smul]; rfl } ‖ψ‖ fun f => by
    change ‖ins j (oneV f) ψ‖ ≤ _
    rw [ins_apply, LinearIsometry.norm_map]
    refine (Lp.norm_prodMul_le _ _).trans (le_of_eq ?_)
    have : ‖oneV f‖ = ‖f‖ := LinearIsometry.norm_map _ f
    rw [this, mul_comm]

theorem insF_apply (j : Fin (n + 1)) (ψ : L2 d L n) (f : L2 d L 1) :
    insF j ψ f = ins j (oneV f) ψ := rfl

/-- Fourier coefficients of an insertion. -/
theorem coeff_ins (j : Fin (n + 1)) (g : B.H1 d L) (ψ : L2 d L n) (K : Fin (n + 1) → Mode d) :
    coeff (ins j g ψ) K = ⟪pw L (K j), g⟫_ℂ * coeff ψ (K ∘ j.succAbove) := by
  rw [A.coeff_eq_inner, planeBasis_eq_ins j, inner_ins, ← A.coeff_eq_inner]

/-- If two functions are related by a factor on the Fourier support of `a`, so are their products
with `a`. -/
theorem inner_eq_mul_of_coeff {a φ χ : L2 d L n} {r : ℂ}
    (h : ∀ K, coeff a K ≠ 0 → coeff χ K = r * coeff φ K) : ⟪a, χ⟫_ℂ = r * ⟪a, φ⟫_ℂ := by
  rw [← (A.planeBasis d L n).tsum_inner_mul_inner a χ, ← (A.planeBasis d L n).tsum_inner_mul_inner a φ,
    ← tsum_mul_left]
  refine tsum_congr fun K => ?_
  rw [← A.coeff_eq_inner, ← A.coeff_eq_inner, ← inner_conj_symm a, ← A.coeff_eq_inner]
  by_cases h0 : coeff a K = 0
  · rw [h0, map_zero, zero_mul, zero_mul, mul_zero]
  · rw [h K h0]; ring

/-- Momenta of an insertion. -/
noncomputable def insD (j : Fin (n + 1)) (f : L2 d L 1) (Df : Fin 1 → Fin d → L2 d L 1)
    (ψ : L2 d L n) (Dψ : Fin n → Fin d → L2 d L n) : Fin (n + 1) → Fin d → L2 d L (n + 1) :=
  j.insertNth (α := fun _ => Fin d → L2 d L (n + 1)) (fun i => insF j ψ (Df 0 i))
    fun s i => ins j (oneV f) (Dψ s i)

theorem insD_same (j : Fin (n + 1)) (f : L2 d L 1) (Df : Fin 1 → Fin d → L2 d L 1)
    (ψ : L2 d L n) (Dψ : Fin n → Fin d → L2 d L n) (i : Fin d) :
    insD j f Df ψ Dψ j i = insF j ψ (Df 0 i) := by
  rw [insD, Fin.insertNth_apply_same]

theorem insD_succAbove (j : Fin (n + 1)) (f : L2 d L 1) (Df : Fin 1 → Fin d → L2 d L 1)
    (ψ : L2 d L n) (Dψ : Fin n → Fin d → L2 d L n) (s : Fin n) (i : Fin d) :
    insD j f Df ψ Dψ (j.succAbove s) i = ins j (oneV f) (Dψ s i) := by
  rw [insD, Fin.insertNth_apply_succAbove]

theorem isMomentum_insD (j : Fin (n + 1)) {f : L2 d L 1} {Df : Fin 1 → Fin d → L2 d L 1}
    {ψ : L2 d L n} {Dψ : Fin n → Fin d → L2 d L n} (hf : IsMomentum f Df)
    (hψ : IsMomentum ψ Dψ) : IsMomentum (ins j (oneV f) ψ) (insD j f Df ψ Dψ) := by
  intro s i K
  refine Fin.succAboveCases j ?_ (fun s => ?_) s
  · rw [insD_same, insF_apply, coeff_ins, coeff_ins, inner_pw_oneV, inner_pw_oneV, hf 0 i, mul_assoc]
  · rw [insD_succAbove, coeff_ins, coeff_ins, hψ s i, Function.comp_apply]; ring

/-- Contracting the slot `j` with `f` commutes with the other momenta. -/
theorem isMomentum_adjoint_ins (j : Fin (n + 1)) (g : B.H1 d L) {φ : L2 d L (n + 1)}
    {Dφ : Fin (n + 1) → Fin d → L2 d L (n + 1)} (hφ : IsMomentum φ Dφ) :
    IsMomentum ((ins j g).adjoint φ) fun s i => (ins j g).adjoint (Dφ (j.succAbove s) i) := by
  intro s i K
  rw [A.coeff_eq_inner, A.coeff_eq_inner, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  refine inner_eq_mul_of_coeff fun K' hK' => ?_
  rw [hφ]
  have h : K' ∘ j.succAbove = K := by
    by_contra h
    refine hK' ?_
    rw [coeff_ins, A.coeff_eq_inner, (A.planeBasis d L n).orthonormal.2 h, mul_zero]
  rw [← h]; rfl

/-- Contracting all slots but `j` with `ψ` keeps the momentum of the slot `j`. -/
theorem isMomentum_adjoint_insF (j : Fin (n + 1)) (ψ : L2 d L n) {φ : L2 d L (n + 1)}
    {Dφ : Fin (n + 1) → Fin d → L2 d L (n + 1)} (hφ : IsMomentum φ Dφ) :
    IsMomentum ((insF j ψ).adjoint φ) fun _ i => (insF j ψ).adjoint (Dφ j i) := by
  intro s i K
  rw [A.coeff_eq_inner, A.coeff_eq_inner, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  refine inner_eq_mul_of_coeff fun K' hK' => ?_
  rw [hφ]
  have h : K' j = K 0 := by
    by_contra h
    refine hK' ?_
    rw [insF_apply, oneV_planeBasis, coeff_ins, orthonormal_pw.2 h, zero_mul]
  rw [h, Subsingleton.elim s 0]

/-- A function of the position `X_j` acts on the inserted factor. -/
theorem mulOp_insF_same {a : Torus d L → ℝ}
    (ha : ∀ (m : ℕ) (j : Fin m), C.BddMeas (d := d) (L := L) fun X => a (X j)) (j : Fin (n + 1))
    (ψ : L2 d L n) (f : L2 d L 1) :
    C.mulOp (fun X => a (X j)) (insF j ψ f) = insF j ψ (C.mulOp (fun X => a (X 0)) f) := by
  have hj : ∀ {p : Torus d L → Prop}, (∀ᵐ x, p x) → ∀ᵐ X : Config d L (n + 1), p (X j) :=
    fun h => C.ae_eval h j
  refine Lp.ext ?_
  filter_upwards [C.coeFn_mulOp (ha _ j) (insF j ψ f), ins_ae j (oneV f) ψ,
    ins_ae j (oneV (C.mulOp (fun X => a (X 0)) f)) ψ, hj (oneV_ae f),
    hj (oneV_ae (C.mulOp (fun X => a (X 0)) f)),
    hj (measurePreserving_diag.quasiMeasurePreserving.ae (C.coeFn_mulOp (ha 1 0) f))]
    with X h1 h2 h3 h4 h5 h6
  rw [h1, insF_apply, insF_apply, h2, h3, h4, h5, h6]
  ring

/-- A function of another position acts on the remaining factor. -/
theorem mulOp_ins_succAbove {a : Torus d L → ℝ}
    (ha : ∀ (m : ℕ) (j : Fin m), C.BddMeas (d := d) (L := L) fun X => a (X j)) (j : Fin (n + 1))
    (s : Fin n) (g : B.H1 d L) (ψ : L2 d L n) :
    C.mulOp (fun X => a (X (j.succAbove s))) (ins j g ψ) =
      ins j g (C.mulOp (fun X => a (X s)) ψ) := by
  refine Lp.ext ?_
  filter_upwards [C.coeFn_mulOp (ha _ (j.succAbove s)) (ins j g ψ), ins_ae j g ψ,
    ins_ae j g (C.mulOp (fun X => a (X s)) ψ), ae_removeNth j (C.coeFn_mulOp (ha n s) ψ)]
    with X h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp only [Function.comp_apply]
  ring

end NYMomentum.I

end
