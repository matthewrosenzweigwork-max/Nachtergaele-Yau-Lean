module

public import NYMomentum.Lib.A.SectorPerm
public import NYMomentum.Lib.D.Box

/-!
# Totality of a basis of the antisymmetric sector on a product of disjoint boxes

A basis of `⋀ⁿ L²(Λ)` is total for continuous functions supported in a product of pairwise
disjoint boxes: antisymmetrize.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.D

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- The product of boxes in which particle `j` has its `i₀`-th coordinate in the `j`-th slice. -/
def jetBox (L : ℝ) (n : ℕ) (i₀ : Fin d) : Set (Fin n → Fin d → ℝ) :=
  {x | ∀ (j : Fin n) (i : Fin d), x j i ∈ Set.Ioo (if i = i₀ then (j : ℝ) * L / n else 0)
    (if i = i₀ then ((j : ℝ) + 1) * L / n else L)}

omit [Fact (0 < L)] in
/-- The product of boxes is open. -/
theorem isOpen_jetBox (i₀ : Fin d) : IsOpen (jetBox L n i₀) := by
  have h : jetBox L n i₀ = ⋂ j : Fin n, ⋂ i : Fin d, (fun x : Fin n → Fin d → ℝ => x j i) ⁻¹'
      Set.Ioo (if i = i₀ then (j : ℝ) * L / n else 0)
        (if i = i₀ then ((j : ℝ) + 1) * L / n else L) := by
    ext x
    simp [jetBox]
  rw [h]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage ((continuous_apply i).comp (continuous_apply j))

/-- The product of boxes is nonempty. -/
theorem nonempty_jetBox (i₀ : Fin d) : (jetBox L n i₀).Nonempty := by
  have hL : 0 < L := Fact.out
  refine ⟨fun j i => ((if i = i₀ then (j : ℝ) * L / n else 0)
    + (if i = i₀ then ((j : ℝ) + 1) * L / n else L)) / 2, fun j i => ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
  have h : (if i = i₀ then (j : ℝ) * L / n else 0)
      < (if i = i₀ then ((j : ℝ) + 1) * L / n else L) := by
    split_ifs
    · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (lt_add_one _) hL) hn
    · exact hL
  exact ⟨by linarith, by linarith⟩

/-- Points of the product of boxes have all coordinates inside the period. -/
theorem mem_Ioo_of_mem_jetBox {i₀ : Fin d} {x : Fin n → Fin d → ℝ} (hx : x ∈ jetBox L n i₀)
    (j : Fin n) (i : Fin d) : x j i ∈ Set.Ioo 0 L := by
  have hL : 0 < L := Fact.out
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
  have h := hx j i
  split_ifs at h with hi
  · have h1 : 0 ≤ (j : ℝ) * L / n := by positivity
    have h2 : ((j : ℝ) + 1) * L / n ≤ L := by
      rw [div_le_iff₀ hn, mul_comm L]
      refine mul_le_mul_of_nonneg_right ?_ hL.le
      exact_mod_cast j.isLt
    exact ⟨h1.trans_lt h.1, h.2.trans_le h2⟩
  · exact h

/-- Nontrivial particle permutations move the product of boxes off itself. -/
theorem comp_notMem_jetBox {i₀ : Fin d} {x : Fin n → Fin d → ℝ} (hx : x ∈ jetBox L n i₀)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) : x ∘ σ ∉ jetBox L n i₀ := by
  intro h
  refine hσ (Equiv.ext fun j => ?_)
  have hL : 0 < L := Fact.out
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
  have h1 := h j i₀
  have h2 := hx (σ j) i₀
  rw [ite_eq_left rfl, ite_eq_left rfl] at h1 h2
  rw [Function.comp_apply] at h1
  have key : ∀ a b : ℕ, (a : ℝ) * L / n < ((b : ℝ) + 1) * L / n → a < b + 1 := by
    intro a b hab
    have h3 := (div_lt_div_iff_of_pos_right hn).1 hab
    exact_mod_cast lt_of_mul_lt_mul_right h3 hL.le
  have h3 := key _ _ (h1.1.trans h2.2)
  have h4 := key _ _ (h2.1.trans h1.2)
  rw [Equiv.Perm.one_apply]
  exact Fin.ext (by omega)

/-- The representative of a configuration in the fundamental box. -/
noncomputable def rep (X : Config d L n) : Fin n → Fin d → ℝ :=
  fun j i => (AddCircle.equivIco L 0 (X j i) : ℝ)

/-- The representative map is measurable. -/
theorem measurable_rep : Measurable (rep : Config d L n → Fin n → Fin d → ℝ) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun i => ?_
  exact measurable_subtypeVal.comp ((AddCircle.measurableEquivIco L 0).measurable.comp
    ((measurable_pi_apply i).comp (measurable_pi_apply j)))

/-- A coordinate representative of a point already in the period is the point itself. -/
theorem rep_cover_apply {x : Fin n → Fin d → ℝ} {j : Fin n} {i : Fin d}
    (h : x j i ∈ Set.Ico 0 L) : rep (cover d L n x) j i = x j i := by
  have h' : x j i ∈ Set.Ico 0 (0 + L) := by rwa [zero_add]
  change ((AddCircle.equivIco L 0 (x j i : AddCircle L)) : ℝ) = x j i
  rw [AddCircle.equivIco_coe_eq h']

/-- A function supported in the product of boxes agrees on the closed fundamental box with its
periodization. -/
theorem apply_rep_cover {i₀ : Fin d} {g : (Fin n → Fin d → ℝ) → ℂ}
    (hg : ∀ x ∉ jetBox L n i₀, g x = 0) {x : Fin n → Fin d → ℝ} (hx : x ∈ box d L n) :
    g (rep (cover d L n x)) = g x := by
  have hL : 0 < L := Fact.out
  by_cases h : ∀ j i, x j i ∈ Set.Ioo 0 L
  · have : rep (cover d L n x) = x := by
      funext j i
      exact rep_cover_apply (Set.Ioo_subset_Ico_self (h j i))
    rw [this]
  · have h0 : x ∉ jetBox L n i₀ := fun hx' => h (mem_Ioo_of_mem_jetBox hx')
    have h1 : rep (cover d L n x) ∉ jetBox L n i₀ := by
      intro hx'
      refine h fun j i => ?_
      have h2 := mem_Ioo_of_mem_jetBox hx' j i
      have h3 : x j i ∈ Set.Icc 0 L := ⟨hx.1 j i, hx.2 j i⟩
      rcases h3.2.lt_or_eq with h4 | h4
      · rwa [rep_cover_apply ⟨h3.1, h4⟩] at h2
      · have h5 : rep (cover d L n x) j i = 0 := by
          have h6 : (x j i : AddCircle L) = ((0 : ℝ) : AddCircle L) := by
            rw [h4, AddCircle.coe_period]
            rfl
          change ((AddCircle.equivIco L 0 (x j i : AddCircle L)) : ℝ) = 0
          rw [h6, AddCircle.equivIco_coe_eq (show (0 : ℝ) ∈ Set.Ico 0 (0 + L) by
            rw [zero_add]; exact ⟨le_rfl, hL⟩)]
        rw [h5] at h2
        exact absurd h2.1 (lt_irrefl _)
    rw [hg _ h0, hg _ h1]

/-- **Totality.** A continuous compactly supported function on the product of boxes which is
orthogonal (bilinearly) to representatives of a basis of the antisymmetric sector vanishes. -/
theorem eq_zero_of_integral_mul_basis (i₀ : Fin d) (φ : HilbertBasis ℕ ℂ (sector d L n))
    (f : ℕ → Config d L n → ℂ) (hfc : ∀ k, Continuous (f k))
    (hφ : ∀ k, ((φ k : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] f k)
    (g : (Fin n → Fin d → ℝ) → ℂ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ jetBox L n i₀) (horth : ∀ k, ∫ x, g x * lift (f k) x = 0) : g = 0 := by
  have : BorelSpace (Config d L n) := Pi.borelSpace
  have hg0 : ∀ x ∉ jetBox L n i₀, g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hgs h)
  set h : Config d L n → ℂ := fun X => conj (g (rep X)) with hh
  have hhm : AEStronglyMeasurable h volume :=
    (Complex.continuous_conj.measurable.comp
      (hg.measurable.comp measurable_rep)).aestronglyMeasurable
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  have hhL : MemLp h 2 (volume : Measure (Config d L n)) :=
    MemLp.of_bound hhm C (Eventually.of_forall fun X => by
      rw [hh, RCLike.norm_conj]
      exact hC _)
  set H : L2 d L n := hhL.toLp h with hH
  set G : L2 d L n := NYMomentum.A.antisymm d L n H with hG
  have hinner : ∀ k, ⟪(φ k : L2 d L n), H⟫_ℂ = 0 := by
    intro k
    rw [L2.inner_def]
    have h1 : (∫ X, ⟪((φ k : L2 d L n) : Config d L n → ℂ) X, H X⟫_ℂ)
        = ∫ X, conj (f k X * g (rep X)) := by
      refine integral_congr_ae ?_
      filter_upwards [hφ k, hhL.coeFn_toLp] with X h2 h3
      rw [h2, hH, h3, RCLike.inner_apply', hh, map_mul]
    have h4 : (∫ X, f k X * g (rep X)) = 0 := by
      have h5 : AEStronglyMeasurable (fun X => f k X * g (rep X))
          (volume : Measure (Config d L n)) :=
        ((hfc k).measurable.mul (hg.measurable.comp measurable_rep)).aestronglyMeasurable
      rw [← (measurePreserving_cover (d := d) (L := L) (n := n)).map_eq,
        integral_map continuous_cover.aemeasurable
          (by rwa [(measurePreserving_cover (d := d) (L := L) (n := n)).map_eq])]
      have h6 : (∫ x in box d L n, f k (cover d L n x) * g (rep (cover d L n x)))
          = ∫ x in box d L n, g x * lift (f k) x := by
        refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
        rw [apply_rep_cover hg0 hx, mul_comm, lift_eq_comp_cover]
        rfl
      rw [h6, setIntegral_eq_integral_of_forall_compl_eq_zero, horth k]
      intro x hx
      have : x ∉ jetBox L n i₀ := fun h => hx
        ⟨fun j i => (mem_Ioo_of_mem_jetBox h j i).1.le,
          fun j i => (mem_Ioo_of_mem_jetBox h j i).2.le⟩
      rw [hg0 x this, zero_mul]
    rw [h1, integral_conj, h4, map_zero]
  have hG0 : G = 0 := by
    have hmem : G ∈ sector d L n := NYMomentum.A.antisymm_mem H
    have h1 : (⟨G, hmem⟩ : sector d L n) = 0 := by
      apply φ.repr.injective
      rw [map_zero]
      ext k
      rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner]
      change ⟪(φ k : L2 d L n), G⟫_ℂ = 0
      rw [hG, NYMomentum.A.inner_antisymm (φ k).2, hinner k]
    exact congrArg Subtype.val h1
  have hGae : ∀ᵐ X ∂(volume : Measure (Config d L n)),
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * h (X ∘ σ) = 0 := by
    have h1 : ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) • NYMomentum.A.permOp σ H
        = 0 := by
      have h2 := hG0
      rw [hG, NYMomentum.A.antisymm_apply] at h2
      exact (smul_eq_zero.1 h2).resolve_left
        (inv_ne_zero (by exact_mod_cast n.factorial_ne_zero))
    have h3 : ∀ᵐ X ∂(volume : Measure (Config d L n)), ∀ σ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) • NYMomentum.A.permOp σ H : L2 d L n) X
          = ((Equiv.Perm.sign σ : ℤ) : ℂ) * h (X ∘ σ) := by
      refine ae_all_iff.2 fun σ => ?_
      have h4 := (measurePreserving_perm (d := d) (L := L) σ).quasiMeasurePreserving.ae_eq_comp
        hhL.coeFn_toLp
      filter_upwards [Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) (NYMomentum.A.permOp σ H),
        NYMomentum.A.coeFn_permOp σ H, h4] with X h5 h6 h7
      rw [h5, Pi.smul_apply, h6, smul_eq_mul]
      exact congrArg _ h7
    have h8 := Lp.coeFn_finsetSum Finset.univ fun σ : Equiv.Perm (Fin n) =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • NYMomentum.A.permOp σ H
    rw [h1] at h8
    filter_upwards [h3, h8, Lp.coeFn_zero ℂ 2 (volume : Measure (Config d L n))] with X h9 h10 h11
    rw [h11, Finset.sum_apply] at h10
    rw [← Finset.sum_congr rfl fun σ _ => h9 σ]
    exact h10.symm
  have hae : ∀ᵐ x ∂volume.restrict (jetBox L n i₀), g x = 0 := by
    have h1 := (measurePreserving_cover (d := d) (L := L) (n := n)).quasiMeasurePreserving.ae hGae
    have hsub : jetBox L n i₀ ⊆ box d L n := fun x hx =>
      ⟨fun j i => (mem_Ioo_of_mem_jetBox hx j i).1.le,
        fun j i => (mem_Ioo_of_mem_jetBox hx j i).2.le⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h1,
      ae_restrict_mem (isOpen_jetBox i₀).measurableSet] with x h2 hx
    have h3 : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → h (cover d L n x ∘ σ) = 0 := by
      intro σ hσ
      have h4 : cover d L n x ∘ σ = cover d L n (x ∘ σ) := rfl
      have h5 : rep (cover d L n (x ∘ σ)) = x ∘ σ := by
        funext j i
        exact rep_cover_apply (Set.Ioo_subset_Ico_self (mem_Ioo_of_mem_jetBox hx (σ j) i))
      simp only [hh]
      rw [h4, h5, hg0 _ (comp_notMem_jetBox hx hσ), map_zero]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))
      (fun σ _ hσ => by rw [h3 σ hσ, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at h2
    have h6 : cover d L n x ∘ (1 : Equiv.Perm (Fin n)) = cover d L n x := rfl
    have h7 : rep (cover d L n x) = x := by
      funext j i
      exact rep_cover_apply (Set.Ioo_subset_Ico_self (mem_Ioo_of_mem_jetBox hx j i))
    rw [h6] at h2
    simpa [hh, h7] using h2
  have hon : Set.EqOn g 0 (jetBox L n i₀) :=
    Measure.eqOn_open_of_ae_eq (μ := volume) hae (isOpen_jetBox i₀) hg.continuousOn
      continuousOn_const
  funext x
  by_cases hx : x ∈ jetBox L n i₀
  · exact hon hx
  · exact hg0 x hx

end NYMomentum.D

end
