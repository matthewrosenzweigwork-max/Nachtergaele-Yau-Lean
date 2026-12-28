module

public import NYMomentum.Defs.Rel
public import NYMomentum.Defs.Sector
public import NYMomentum.Lib.B.Antisymm

/-!
# Two particle functions in centre of mass and relative coordinates

The map `(c, r) ↦ (c + r/2, c - r/2)` has bounded multiplicity on bounded sets of `r`; hence a
square integrable two particle function is, for a.e. centre of mass, locally integrable in the
relative coordinate, and a.e. identities pass to the relative coordinates.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.J

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The two particle configuration space carries the Borel sigma algebra. -/
local instance : BorelSpace (Config d L 2) := Pi.borelSpace

/-- The projection of `ℝ^d` onto the torus. -/
@[expose] noncomputable def proj (L : ℝ) (r : Space d) : Torus d L := fun i => (r i : AddCircle L)

omit [Fact (0 < L)] in
/-- The projection is continuous. -/
theorem continuous_proj : Continuous (proj (d := d) L) :=
  continuous_pi fun i => (AddCircle.continuous_mk' L).comp (PiLp.continuous_apply 2 _ i)

/-- Integrals of periodic functions over a ball are bounded by a multiple of the torus integral. -/
theorem exists_lintegral_proj_le (ρ : ℝ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ G : Torus d L → ℝ≥0∞, Measurable G →
      ∫⁻ r in Metric.closedBall (0 : Space d) ρ, G (proj L r) ≤ C * ∫⁻ y, G y := by
  have hL : 0 < L := Fact.out
  obtain ⟨N, hN⟩ := exists_nat_gt (ρ / L + 1)
  set s : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N with hs
  refine ⟨s.card, ENNReal.natCast_ne_top _, fun G hG => ?_⟩
  set Q : (Fin d → ℤ) → Set (Fin d → ℝ) := fun k =>
    Set.univ.pi fun i => Set.Ioc (k i * L) (k i * L + L) with hQ
  have hGp : Measurable fun y : Fin d → ℝ => G fun i => (y i : AddCircle L) :=
    hG.comp (Measurable.of_eval fun i =>
      (AddCircle.continuous_mk' L).measurable.comp (measurable_pi_apply i))
  have hcube : ∀ k, ∫⁻ y in Q k, G (fun i => (y i : AddCircle L)) = ∫⁻ y, G y := by
    intro k
    have h1 : MeasurePreserving (fun (y : Fin d → ℝ) (i : Fin d) => (y i : AddCircle L))
        (Measure.pi fun i : Fin d => volume.restrict (Set.Ioc (k i * L) (k i * L + L)))
        volume :=
      measurePreserving_pi _ _ fun i => AddCircle.measurePreserving_mk L (k i * L)
    have hr : volume.restrict (Q k) =
        Measure.pi fun i : Fin d => volume.restrict (Set.Ioc (k i * L) (k i * L + L)) := by
      rw [hQ, volume_pi, Measure.restrict_pi_pi]
    rw [hr]
    exact h1.lintegral_comp hG
  have hsub : (WithLp.toLp 2 : (Fin d → ℝ) → Space d) ⁻¹' Metric.closedBall 0 ρ ⊆
      ⋃ k ∈ s, Q k := by
    intro y hy
    rw [Set.mem_preimage, mem_closedBall_zero_iff] at hy
    refine Set.mem_iUnion₂.2 ⟨fun i => ⌈y i / L⌉ - 1, ?_, ?_⟩
    · rw [hs, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have h1 : |y i| ≤ ρ := by
        have h := (PiLp.norm_apply_le (WithLp.toLp 2 y) i).trans hy
        rwa [Real.norm_eq_abs] at h
      have h2 : |y i / L| ≤ ρ / L := by
        rw [abs_div, abs_of_pos hL]
        gcongr
      rw [abs_le] at h2
      have h3 := Int.ceil_lt_add_one (y i / L)
      have h4 := Int.le_ceil (y i / L)
      have h5 : ((-(N : ℤ) : ℤ) : ℝ) ≤ ((⌈y i / L⌉ - 1 : ℤ) : ℝ) := by
        push_cast
        linarith [h2.1]
      have h6 : ((⌈y i / L⌉ - 1 : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
        push_cast
        linarith [h2.2]
      exact ⟨Int.cast_le.1 h5, Int.cast_le.1 h6⟩
    · intro i _
      have h3 := Int.ceil_lt_add_one (y i / L)
      have h4 := Int.le_ceil (y i / L)
      have e : y i / L * L = y i := div_mul_cancel₀ _ hL.ne'
      rw [Set.mem_Ioc]
      push_cast
      constructor
      · have := mul_lt_mul_of_pos_right (sub_lt_iff_lt_add.2 h3) hL
        rwa [e] at this
      · have := mul_le_mul_of_nonneg_right h4 hL.le
        rw [e] at this
        linarith
  have h1 : ∫⁻ r in Metric.closedBall (0 : Space d) ρ, G (proj L r) =
      ∫⁻ y in (WithLp.toLp 2 : (Fin d → ℝ) → Space d) ⁻¹' Metric.closedBall 0 ρ,
        G fun i => (y i : AddCircle L) :=
    ((PiLp.volume_preserving_toLp (Fin d)).setLIntegral_comp_preimage
      Metric.isClosed_closedBall.measurableSet (hG.comp continuous_proj.measurable)).symm
  rw [h1]
  calc ∫⁻ y in (WithLp.toLp 2 : (Fin d → ℝ) → Space d) ⁻¹' Metric.closedBall 0 ρ,
        G (fun i => (y i : AddCircle L))
      ≤ ∫⁻ y in ⋃ k ∈ s, Q k, G fun i => (y i : AddCircle L) := lintegral_mono_set hsub
    _ ≤ ∑ k ∈ s, ∫⁻ y in Q k, G fun i => (y i : AddCircle L) := by
        rw [← lintegral_finsetSum_measure]
        refine lintegral_mono' (Measure.le_iff.2 fun t ht => ?_) le_rfl
        rw [FunLike.coe_sum, Finset.sum_apply]
        simp only [Measure.restrict_apply ht, Set.inter_iUnion₂]
        exact measure_biUnion_finset_le _ _
    _ = s.card * ∫⁻ y, G y := by
        rw [Finset.sum_congr rfl fun k _ => hcube k, Finset.sum_const, nsmul_eq_mul]

omit [Fact (0 < L)] in
/-- The change to relative coordinates is continuous. -/
theorem continuous_rel : Continuous fun p : Torus d L × Space d => rel L p.1 p.2 := by
  have h : ∀ i : Fin d, Continuous fun p : Torus d L × Space d =>
      ((p.2 i / 2 : ℝ) : AddCircle L) := fun i =>
    (AddCircle.continuous_mk' L).comp
      (((PiLp.continuous_apply 2 _ i).comp continuous_snd).div_const 2)
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact continuous_pi fun i => ((continuous_apply i).comp continuous_fst).add (h i)
  · exact continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub (h i)

/-- A bound of the integral in relative coordinates by the integral over configurations. -/
theorem exists_lintegral_rel_le (ρ : ℝ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ h : Config d L 2 → ℝ≥0∞, Measurable h →
      ∫⁻ c, ∫⁻ r in Metric.closedBall (0 : Space d) ρ, h (rel L c r) ≤ C * ∫⁻ X, h X := by
  obtain ⟨C, hC, hb⟩ := exists_lintegral_proj_le (d := d) (L := L) ρ
  refine ⟨C, hC, fun h hh => ?_⟩
  have hm : Measurable fun p : Torus d L × Space d => h (rel L p.1 p.2) :=
    hh.comp continuous_rel.measurable
  have hpair : Measurable fun p : Torus d L × Torus d L => h ![p.1, p.2] := by
    refine hh.comp (Measurable.of_eval fun j => ?_)
    fin_cases j
    · exact measurable_fst
    · exact measurable_snd
  have hsub : Measurable fun p : Torus d L × Space d => h ![p.1, p.1 - proj L p.2] :=
    hpair.comp (measurable_fst.prodMk
      (measurable_fst.sub (continuous_proj.measurable.comp measurable_snd)))
  have h1 : ∀ r : Space d, ∫⁻ c, h (rel L c r) = ∫⁻ x, h ![x, x - proj L r] := by
    intro r
    rw [← lintegral_add_right_eq_self (fun x : Torus d L => h ![x, x - proj L r])
      (fun i => ((r i / 2 : ℝ) : AddCircle L))]
    refine lintegral_congr fun c => congrArg h ?_
    have e : ∀ i, c i + ((r i / 2 : ℝ) : AddCircle L) - (r i : AddCircle L) =
        c i - ((r i / 2 : ℝ) : AddCircle L) := by
      intro i
      have : (r i : AddCircle L) =
          ((r i / 2 : ℝ) : AddCircle L) + ((r i / 2 : ℝ) : AddCircle L) := by
        rw [← AddCircle.coe_add, add_halves]
      rw [this]
      abel
    funext j
    fin_cases j
    · rfl
    · funext i
      exact (e i).symm
  have h2 : ∫⁻ x, ∫⁻ y, h ![x, y] = ∫⁻ X, h X := by
    rw [lintegral_lintegral hpair.aemeasurable, ← Measure.volume_eq_prod]
    rw [← (volume_preserving_finTwoArrow (Torus d L)).lintegral_comp hpair]
    refine lintegral_congr fun X => congrArg h ?_
    funext j
    fin_cases j <;> rfl
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun (r : Space d) (x : Torus d L) => h ![x, x - proj L r])
    (hsub.comp measurable_swap).aemeasurable]
  refine (lintegral_mono fun x => ?_).trans_eq
    ((lintegral_const_mul C hpair.lintegral_prod_right').trans (by rw [h2]))
  have h3 := hb (fun y => h ![x, x - y])
    (hpair.comp (measurable_const.prodMk (measurable_const.sub measurable_id)))
  refine h3.trans_eq ?_
  rw [lintegral_sub_left_eq_self (fun y => h ![x, y]) x]

/-- A property which holds almost everywhere holds for a.e. centre of mass and a.e. relative
coordinate. -/
theorem ae_ae_rel {P : Config d L 2 → Prop} (hP : ∀ᵐ X, P X) :
    ∀ᵐ c : Torus d L, ∀ᵐ r : Space d, P (rel L c r) := by
  obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have hn : ∀ n : ℕ, ∀ᵐ c : Torus d L, ∀ᵐ r : Space d,
      r ∈ Metric.closedBall (0 : Space d) n → rel L c r ∉ t := by
    intro n
    obtain ⟨C, -, hb⟩ := exists_lintegral_rel_le (d := d) (L := L) n
    have hm : Measurable fun p : Torus d L × Space d =>
        t.indicator (fun _ => (1 : ℝ≥0∞)) (rel L p.1 p.2) :=
      (measurable_const.indicator htm).comp continuous_rel.measurable
    have h0 : ∫⁻ c : Torus d L, ∫⁻ r in Metric.closedBall (0 : Space d) n,
        t.indicator (fun _ => (1 : ℝ≥0∞)) (rel L c r) = 0 := by
      refine le_antisymm ?_ zero_le
      refine (hb _ (measurable_const.indicator htm)).trans_eq ?_
      rw [lintegral_indicator_const htm, ht0, mul_zero, mul_zero]
    rw [lintegral_eq_zero_iff hm.lintegral_prod_right'] at h0
    filter_upwards [h0] with c hc
    have hc' := (lintegral_eq_zero_iff (hm.comp measurable_prodMk_left)).1 hc
    refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).1 ?_
    filter_upwards [hc'] with r hr hmem
    change t.indicator (fun _ => (1 : ℝ≥0∞)) (rel L c r) = 0 at hr
    rw [Set.indicator_of_mem hmem] at hr
    exact one_ne_zero hr
  filter_upwards [ae_all_iff.2 hn] with c hc
  filter_upwards [ae_all_iff.2 hc] with r hr
  obtain ⟨n, hn⟩ := exists_nat_ge ‖r‖
  by_contra h
  exact hr n (mem_closedBall_zero_iff.2 hn) (ht h)

/-- For a.e. centre of mass an integrable function is locally integrable in the relative
coordinate. -/
theorem ae_locallyIntegrable_rel {f : Config d L 2 → ℂ} (hf : Integrable f) :
    ∀ᵐ c : Torus d L, LocallyIntegrable fun r : Space d => f (rel L c r) := by
  obtain ⟨g, hg, hfg⟩ := hf.aestronglyMeasurable
  have hgi : Integrable g := hf.congr hfg
  have hn : ∀ n : ℕ, ∀ᵐ c : Torus d L, ∫⁻ r in Metric.closedBall (0 : Space d) n,
      ‖g (rel L c r)‖ₑ < ∞ := by
    intro n
    obtain ⟨C, hC, hb⟩ := exists_lintegral_rel_le (d := d) (L := L) n
    have hm : Measurable fun p : Torus d L × Space d => ‖g (rel L p.1 p.2)‖ₑ :=
      (hg.comp_measurable continuous_rel.measurable).eNorm
    refine ae_lt_top hm.lintegral_prod_right' (ne_top_of_le_ne_top ?_ (hb _ hg.eNorm))
    exact ENNReal.mul_ne_top hC hgi.2.ne
  filter_upwards [ae_all_iff.2 hn, ae_ae_rel hfg] with c hc hcf
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Space d)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine IntegrableOn.mono_set ?_ (hR.trans (Metric.closedBall_subset_closedBall hn))
  have hsm : StronglyMeasurable fun r : Space d => g (rel L c r) :=
    hg.comp_measurable (continuous_rel.measurable.comp measurable_prodMk_left)
  have h : IntegrableOn (fun r : Space d => g (rel L c r)) (Metric.closedBall 0 n) :=
    ⟨hsm.aestronglyMeasurable, hc n⟩
  exact h.congr (ae_restrict_of_ae (hcf.mono fun r hr => hr.symm))

omit [Fact (0 < L)] in
/-- Reflecting the relative coordinate exchanges the particles. -/
theorem rel_neg (c : Torus d L) (r : Space d) :
    rel L c (-r) = rel L c r ∘ Equiv.swap 0 1 := by
  have e : ∀ i, (((-r) i / 2 : ℝ) : AddCircle L) = -((r i / 2 : ℝ) : AddCircle L) := by
    intro i
    rw [← AddCircle.coe_neg, PiLp.neg_apply, neg_div]
  funext j i
  fin_cases j
  · change c i + (((-r) i / 2 : ℝ) : AddCircle L) = c i - ((r i / 2 : ℝ) : AddCircle L)
    rw [e, ← sub_eq_add_neg]
  · change c i - (((-r) i / 2 : ℝ) : AddCircle L) = c i + ((r i / 2 : ℝ) : AddCircle L)
    rw [e, sub_neg_eq_add]

/-- (553-555): a two particle wave function is antisymmetric, odd in the relative coordinate, and
its integral over every ball in the relative coordinate vanishes. -/
theorem two_particle_odd (ψ : sector d L 2) :
    (∀ᵐ X : Config d L 2,
      ((ψ : L2 d L 2) : Config d L 2 → ℂ) ![X 1, X 0] =
        -((ψ : L2 d L 2) : Config d L 2 → ℂ) X) ∧
    ∀ᵐ c : Torus d L,
      LocallyIntegrable (fun r : Space d => ((ψ : L2 d L 2) : Config d L 2 → ℂ) (rel L c r)) ∧
      (∀ᵐ r : Space d, ((ψ : L2 d L 2) : Config d L 2 → ℂ) (rel L c (-r)) =
        -((ψ : L2 d L 2) : Config d L 2 → ℂ) (rel L c r)) ∧
      ∀ ρ : ℝ, ∫ r in Metric.ball (0 : Space d) ρ,
        ((ψ : L2 d L 2) : Config d L 2 → ℂ) (rel L c r) = 0 := by
  set f : Config d L 2 → ℂ := ((ψ : L2 d L 2) : Config d L 2 → ℂ) with hf
  have hodd : ∀ᵐ X : Config d L 2, f (X ∘ Equiv.swap 0 1) = -f X := by
    have h := (B.mem_sector_iff (ψ : L2 d L 2)).1 ψ.2 (Equiv.swap 0 1)
    filter_upwards [h] with X hX
    have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := Equiv.Perm.sign_swap (by decide)
    simp only [hs] at hX
    simpa [← hf] using hX
  refine ⟨?_, ?_⟩
  · filter_upwards [hodd] with X hX
    have e : X ∘ Equiv.swap 0 1 = ![X 1, X 0] := by
      funext j
      fin_cases j <;> simp
    rwa [e] at hX
  · have hi : Integrable f := (Lp.memLp (ψ : L2 d L 2)).integrable one_le_two
    filter_upwards [ae_locallyIntegrable_rel hi, ae_ae_rel hodd] with c h1 h2
    have h3 : ∀ᵐ r : Space d, f (rel L c (-r)) = -f (rel L c r) := by
      filter_upwards [h2] with r hr
      rw [rel_neg]
      exact hr
    refine ⟨h1, h3, fun ρ => ?_⟩
    have h4 : ∫ r in Metric.ball (0 : Space d) ρ, f (rel L c (-r)) =
        ∫ r in Metric.ball (0 : Space d) ρ, f (rel L c r) := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
        ← integral_neg_eq_self ((Metric.ball (0 : Space d) ρ).indicator fun r => f (rel L c r))]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      dsimp only
      by_cases hr : r ∈ Metric.ball (0 : Space d) ρ
      · have h : -r ∈ Metric.ball (0 : Space d) ρ := by simpa using hr
        rw [Set.indicator_of_mem hr, Set.indicator_of_mem h]
      · have h : -r ∉ Metric.ball (0 : Space d) ρ := by simpa using hr
        rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem h]
    have h5 : ∫ r in Metric.ball (0 : Space d) ρ, f (rel L c (-r)) =
        -∫ r in Metric.ball (0 : Space d) ρ, f (rel L c r) := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_restrict_of_ae h3)
    rw [h4] at h5
    exact CharZero.eq_neg_self_iff.1 h5

end NYMomentum.J

end
