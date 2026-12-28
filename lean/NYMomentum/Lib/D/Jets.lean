module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import NYMomentum.Defs.IsAnalytic
public import NYMomentum.Lib.D.JetDual
public import NYMomentum.Lib.D.JetDensity

/-!
# Recovery of the coefficients

The proof of `l:jets`: the jets of an analytic basis of the antisymmetric sector span `ℂᵐ` at
some point.
-/

open MeasureTheory Filter Topology Matrix
open scoped ENNReal InnerProductSpace ContDiff

public section

namespace NYMomentum.D

/-- From a spanning family made of two parts one can select a square matrix with nonzero
determinant, using a maximal independent set from the first part. -/
theorem exists_rows_of_union {J : Type*} [Fintype J] [DecidableEq J] (w : ℕ → J → ℂ) :
    ∃ p : J → ℕ ⊕ J,
      LinearIndependent ℂ (fun ρ => Sum.elim w (fun c => Pi.single c 1) (p ρ)) ∧
      Nat.card {ρ : J // (p ρ).isLeft} = Module.finrank ℂ (Submodule.span ℂ (Set.range w)) := by
  classical
  obtain ⟨b₁, hb₁s, hb₁span, hb₁li⟩ := exists_linearIndependent ℂ (Set.range w)
  set e : J → J → ℂ := fun c => Pi.single c 1 with he
  set t : Set (J → ℂ) := b₁ ∪ Set.range e with ht
  have hb₁t : b₁ ⊆ t := Set.subset_union_left
  have hli : LinearIndepOn ℂ id b₁ := hb₁li
  set b := hli.extend hb₁t with hb
  have hbli : LinearIndependent ℂ ((↑) : b → J → ℂ) := hli.linearIndepOn_extend hb₁t
  have hbt : b ⊆ t := hli.extend_subset hb₁t
  have hb₁b : b₁ ⊆ b := hli.subset_extend hb₁t
  have hbspan : Submodule.span ℂ b = ⊤ := by
    refine eq_top_iff.2 ?_
    have h1 : Submodule.span ℂ (Set.range e) = ⊤ := by
      have h2 : e = Pi.basisFun ℂ J := by
        funext c
        rw [Pi.basisFun_apply]
      rw [h2]
      exact (Pi.basisFun ℂ J).span_eq
    rw [← h1, Submodule.span_le]
    exact Set.Subset.trans Set.subset_union_right
      (hli.subset_span_extend hb₁t)
  set B : Module.Basis b ℂ (J → ℂ) := Module.Basis.mk hbli (by
    rw [Subtype.range_coe]
    exact hbspan.ge) with hB
  have : Fintype b := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card J = Fintype.card b := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_pi]
  set β : J ≃ b := Fintype.equivOfCardEq hcard with hβ
  have hw : ∀ v ∈ b₁, ∃ k, w k = v := fun v hv => hb₁s hv
  have hsingle : ∀ v ∈ b, v ∉ b₁ → ∃ c, e c = v := by
    intro v hv hv1
    exact (hbt hv).resolve_left hv1
  set p : J → ℕ ⊕ J := fun ρ =>
    if h : (β ρ : J → ℂ) ∈ b₁ then Sum.inl (hw _ h).choose
    else Sum.inr (hsingle _ (β ρ).2 h).choose with hp
  have hrow : ∀ ρ, Sum.elim w e (p ρ) = (β ρ : J → ℂ) := by
    intro ρ
    by_cases h : (β ρ : J → ℂ) ∈ b₁
    · simp only [hp, dite_eq_left h, Sum.elim_inl]
      exact (hw _ h).choose_spec
    · simp only [hp, dite_eq_right h, Sum.elim_inr]
      exact (hsingle _ (β ρ).2 h).choose_spec
  refine ⟨p, ?_, ?_⟩
  · have h1 : (fun ρ => Sum.elim w e (p ρ)) = ((↑) : b → J → ℂ) ∘ β := funext hrow
    rw [h1]
    exact hbli.comp β β.injective
  · have hleft : ∀ ρ, (p ρ).isLeft ↔ (β ρ : J → ℂ) ∈ b₁ := by
      intro ρ
      by_cases h : (β ρ : J → ℂ) ∈ b₁
      · simp [hp, h]
      · simp [hp, h]
    have h1 : {ρ : J // (p ρ).isLeft} ≃ b₁ :=
      (Equiv.subtypeEquiv β (q := fun v : b => (v : J → ℂ) ∈ b₁) hleft).trans
        (Equiv.subtypeSubtypeEquivSubtype fun h => hb₁b h)
    rw [Nat.card_congr h1, ← hb₁span]
    have : Fintype b₁ := (hb₁li.setFinite).fintype
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, ← finrank_span_set_eq_card hb₁li]

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The jets of a total smooth family span at some point. -/
theorem exists_det_jetR_ne_zero (i₀ : Fin d) {F : ℕ → (Fin n → Fin d → ℝ) → ℂ}
    (hF : ∀ k, ContDiff ℝ ∞ (F k)) {O : Set (Fin n → Fin d → ℝ)} (hO : IsOpen O)
    (hOne : O.Nonempty)
    (htot : ∀ g : (Fin n → Fin d → ℝ) → ℂ, Continuous g → HasCompactSupport g → tsupport g ⊆ O →
      (∀ k, ∫ x, g x * F k x = 0) → g = 0) :
    ∃ k : JetIdx n d → ℕ, ∃ x, (Matrix.of fun r c => jetR (F (k r)) x c).det ≠ 0 := by
  classical
  by_contra hneg
  push Not at hneg
  set R : (Fin n → Fin d → ℝ) → ℕ := fun x =>
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun k => jetR (F k) x)) with hR
  have hRle : ∀ x, R x ≤ Fintype.card (JetIdx n d) := fun x =>
    (Submodule.finrank_le _).trans_eq (Module.finrank_pi ℂ)
  have himg : (R '' O).Finite :=
    (Set.finite_Iic (Fintype.card (JetIdx n d))).subset (by
      rintro _ ⟨x, -, rfl⟩
      exact hRle x)
  obtain ⟨x₀, hx₀, hmax⟩ : ∃ x₀ ∈ O, ∀ x ∈ O, R x ≤ R x₀ := by
    obtain ⟨m, ⟨x₀, hx₀, rfl⟩, hm⟩ := Set.exists_max_image (R '' O) id himg (hOne.image R)
    exact ⟨x₀, hx₀, fun x hx => hm _ ⟨x, hx, rfl⟩⟩
  obtain ⟨p, hpli, hpcard⟩ := exists_rows_of_union fun k => jetR (F k) x₀
  set M : (Fin n → Fin d → ℝ) → Matrix (JetIdx n d) (JetIdx n d) ℂ := fun x =>
    Matrix.of fun ρ => Sum.elim (fun k => jetR (F k) x) (fun c => Pi.single c 1) (p ρ) with hM
  have hrowM : ∀ x ρ, M x ρ
      = Sum.elim (fun k => jetR (F k) x) (fun c => Pi.single c 1) (p ρ) := fun _ _ => rfl
  have hdet0 : (M x₀).det ≠ 0 := by
    have h1 : LinearIndependent ℂ (M x₀).row := hpli
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_row_iff_isUnit.1 h1)).ne_zero
  obtain ⟨ρ₀, c₀, hρ₀⟩ : ∃ ρ₀ c₀, p ρ₀ = Sum.inr c₀ := by
    by_contra h
    push Not at h
    have hk : ∀ ρ, ∃ k, p ρ = Sum.inl k := by
      intro ρ
      rcases hp : p ρ with k | c
      · exact ⟨k, rfl⟩
      · exact absurd hp (h ρ c)
    choose k hk using hk
    refine hdet0 ?_
    have h1 : M x₀ = Matrix.of fun r c => jetR (F (k r)) x₀ c := by
      funext ρ
      rw [hrowM, hk ρ]
      rfl
    rw [h1]
    exact hneg k x₀
  have hsmooth : ∀ ρ c, ContDiff ℝ ∞ fun x => M x ρ c := by
    intro ρ c
    rcases hp : p ρ with k | c'
    · have h1 : (fun x => M x ρ c) = fun x => jetR (F k) x c := by
        funext x
        rw [hrowM, hp]
        rfl
      rw [h1]
      exact contDiff_jetR (hF k) c
    · have h1 : (fun x => M x ρ c) = fun _ => (Pi.single c' 1 : JetIdx n d → ℂ) c := by
        funext x
        rw [hrowM, hp]
        rfl
      rw [h1]
      exact contDiff_const
  have hdetsmooth : ∀ A : (Fin n → Fin d → ℝ) → Matrix (JetIdx n d) (JetIdx n d) ℂ,
      (∀ ρ c, ContDiff ℝ ∞ fun x => A x ρ c) → ContDiff ℝ ∞ fun x => (A x).det := by
    intro A hA
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hA _ _)
  set v : JetIdx n d → (Fin n → Fin d → ℝ) → ℂ := fun c x =>
    ((M x).updateRow ρ₀ (Pi.single c 1)).det with hv
  have hvs : ∀ c, ContDiff ℝ ∞ (v c) := by
    intro c
    refine hdetsmooth _ fun ρ c' => ?_
    by_cases hρ : ρ = ρ₀
    · subst hρ
      simp only [Matrix.updateRow_self]
      exact contDiff_const
    · simp only [Matrix.updateRow_ne hρ]
      exact hsmooth ρ c'
  set O' : Set (Fin n → Fin d → ℝ) := O ∩ {x | (M x).det ≠ 0} with hO'
  have hO'o : IsOpen O' :=
    hO.inter (isOpen_ne_fun (hdetsmooth M hsmooth).continuous continuous_const)
  have hx₀' : x₀ ∈ O' := ⟨hx₀, hdet0⟩
  have hexp : ∀ x (u : JetIdx n d → ℂ),
      ∑ c, v c x * u c = ((M x).updateRow ρ₀ u).det := by
    intro x u
    set ℓ : (JetIdx n d → ℂ) →ₗ[ℂ] ℂ :=
      (Matrix.detRowAlternating.toMultilinearMap.toLinearMap (M x) ρ₀) with hℓ
    have hℓ' : ∀ u, ℓ u = ((M x).updateRow ρ₀ u).det := fun _ => rfl
    have hu : u = ∑ c, u c • (Pi.single c 1 : JetIdx n d → ℂ) := pi_eq_sum_univ' u
    rw [← hℓ']
    conv_rhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm, hℓ']
  have hann : ∀ k, ∀ x ∈ O', ∑ c, v c x * jetR (F k) x c = 0 := by
    intro k x hx
    rw [hexp]
    set ℓ : (JetIdx n d → ℂ) →ₗ[ℂ] ℂ :=
      (Matrix.detRowAlternating.toMultilinearMap.toLinearMap (M x) ρ₀) with hℓ
    have hℓ' : ∀ u, ℓ u = ((M x).updateRow ρ₀ u).det := fun _ => rfl
    rw [← hℓ']
    have hli : LinearIndependent ℂ (M x).row :=
      Matrix.linearIndependent_row_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx.2))
    set S : Set (JetIdx n d) := {ρ | (p ρ).isLeft} with hS
    set V := Submodule.span ℂ (Set.range fun k => jetR (F k) x) with hV
    set W := Submodule.span ℂ (Set.range fun ρ : S => M x ρ.1) with hW
    have hWV : W ≤ V := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨ρ, hρ⟩, rfl⟩
      obtain ⟨k', hk'⟩ := Sum.isLeft_iff.1 hρ
      change M x ρ ∈ V
      rw [hrowM, hk']
      exact Submodule.subset_span ⟨k', rfl⟩
    have hWrank : Module.finrank ℂ W = Nat.card S := by
      rw [hW, finrank_span_eq_card (b := fun ρ : S => M x ρ.1)
        (hli.comp _ Subtype.val_injective), Nat.card_eq_fintype_card]
    have hVW : W = V := by
      refine Submodule.eq_of_le_of_finrank_le hWV ?_
      rw [hWrank]
      exact (hmax x hx.1).trans_eq hpcard.symm
    have hker : V ≤ LinearMap.ker ℓ := by
      rw [← hVW]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨ρ, hρ⟩, rfl⟩
      have hne : ρ ≠ ρ₀ := by
        rintro rfl
        have h1 : (p ρ).isLeft := hρ
        rw [hρ₀] at h1
        exact Bool.false_ne_true h1
      change ℓ (M x ρ) = 0
      rw [hℓ']
      refine Matrix.det_zero_of_row_eq hne ?_
      rw [Matrix.updateRow_ne hne, Matrix.updateRow_self]
    exact hker (Submodule.subset_span ⟨k, rfl⟩)
  have h0 := eq_zero_of_annihilates i₀ hF hO'o Set.inter_subset_left htot hvs hann x₀ hx₀' c₀
  refine hdet0 ?_
  have h1 : (Pi.single c₀ 1 : JetIdx n d → ℂ) = M x₀ ρ₀ := by
    rw [hrowM, hρ₀]
    rfl
  rw [hv] at h0
  simp only [h1, Matrix.updateRow_eq_self] at h0
  exact h0

/-- `l:jets`. -/
theorem exists_det_jet_ne_zero (hd : 1 ≤ d) (φ : HilbertBasis ℕ ℂ (sector d L n))
    (f : ℕ → Config d L n → ℂ) (hf : ∀ k, IsAnalytic (f k))
    (hφ : ∀ k, ((φ k : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] f k) :
    ∃ k : Fin n ⊕ (Fin n × Fin d) ⊕ Unit → ℕ, ∃ x,
      (Matrix.of fun r c => jet (f (k r)) x c).det ≠ 0 := by
  have hF : ∀ k, ContDiff ℝ ∞ (lift (f k)) := fun k =>
    contDiff_iff_contDiffAt.2 fun x => (hf k x (Set.mem_univ x)).contDiffAt
  have hfc : ∀ k, Continuous (f k) := fun k => continuous_of_continuous_lift (hF k).continuous
  have hsmooth : ∀ k, ∀ w : Fin n → Fin d → ℝ, (fun x => lineDeriv ℝ (lift (f k)) x w)
      = dd w (lift (f k)) := fun k w => funext fun x =>
    ((hF k).differentiable (by simp) x).lineDeriv_eq_fderiv
  have hjet : ∀ k x, jet (f k) x = jetR (lift (f k)) x := by
    intro k x
    funext c
    rcases c with j | ⟨j, i⟩ | u
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : partialD j i (lift (f k)) = dd (dirv j i) (lift (f k)) := hsmooth k _
      change lineDeriv ℝ (partialD j i (lift (f k))) x (dirv j i) = _
      rw [h1]
      exact ((contDiff_dd _ (hF k)).differentiable (by simp) x).lineDeriv_eq_fderiv
    · exact congrFun (hsmooth k (dirv j i)) x
    · rfl
  obtain ⟨k, x, hk⟩ := exists_det_jetR_ne_zero (d := d) (n := n) ⟨0, hd⟩ hF
    (isOpen_jetBox (L := L) (n := n) ⟨0, hd⟩) (nonempty_jetBox (L := L) (n := n) ⟨0, hd⟩)
    (fun g hg hgc hgs horth =>
      eq_zero_of_integral_mul_basis (L := L) ⟨0, hd⟩ φ f hfc hφ g hg hgc hgs horth)
  refine ⟨k, x, ?_⟩
  simp only [hjet]
  exact hk

end NYMomentum.D

end
