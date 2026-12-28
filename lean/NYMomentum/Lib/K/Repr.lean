module

public import NYMomentum.Lib.K.Drift

/-!
# Representatives of the multipliers, and bounds of the test functions

The local form only depends on the classes of the multipliers up to null sets, so they may be taken
bounded everywhere. A test function has one radius and one bound for all norms that are used.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ} {βs R : ℝ}

/-- The local form only depends on the classes of the multipliers. -/
theorem localForm_congr {L : ℝ} [Fact (0 < L)] {n : ℕ} (W : Interaction d R)
    {m m' : Multipliers d L βs}
    (h : ∀ᵐ x, m'.ζ x = m.ζ x ∧ m'.ξ x = m.ξ x ∧ m'.β x = m.β x) (f g : L2 d L n)
    (Df Dg : Fin n → Fin d → L2 d L n) : localForm W m' f g Df Dg = localForm W m f g Df Dg := by
  have h1 : ∀ᵐ X : Config d L n, ∀ j,
      m'.ζ (X j) = m.ζ (X j) ∧ m'.ξ (X j) = m.ξ (X j) ∧ m'.β (X j) = m.β (X j) := by
    refine ae_all_iff.2 fun j => ?_
    have hq : QuasiMeasurePreserving (fun X : Config d L n => X j) volume volume :=
      Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure (Torus d L))) j
    exact hq.ae h
  refine integral_congr_ae ?_
  filter_upwards [h1] with X hX
  simp only [(hX _).1, (hX _).2.1, (hX _).2.2]

/-- The operator only depends on the classes of the multipliers. -/
theorem localGraph_congr {L : ℝ} [Fact (0 < L)] (W : Interaction d R) {m m' : Multipliers d L βs}
    (h : ∀ᵐ x, m'.ζ x = m.ζ x ∧ m'.ξ x = m.ξ x ∧ m'.β x = m.β x) (n : ℕ) :
    localGraph W m' n = localGraph W m n := by
  refine Submodule.ext fun u => ?_
  change (∃ Dψ, IsMomentum (u.1 : L2 d L n) Dψ ∧
    ∀ (φ : sector d L n) (Dφ), IsMomentum (φ : L2 d L n) Dφ →
      localForm W m' (φ : L2 d L n) (u.1 : L2 d L n) Dφ Dψ = ⟪φ, u.2⟫_ℂ) ↔
    (∃ Dψ, IsMomentum (u.1 : L2 d L n) Dψ ∧
    ∀ (φ : sector d L n) (Dφ), IsMomentum (φ : L2 d L n) Dφ →
      localForm W m (φ : L2 d L n) (u.1 : L2 d L n) Dφ Dψ = ⟪φ, u.2⟫_ℂ)
  simp only [localForm_congr W h]

/-- **Multipliers bounded everywhere.** -/
theorem exists_repr (m : Multipliers d 1 βs) :
    ∃ (m' : Multipliers d 1 βs) (C₀ : ℝ), 0 ≤ C₀ ∧ PB m' C₀ ∧ (∀ x, βs ≤ m'.β x) ∧
      ∀ (L : ℝ) [Fact (0 < L)] (W : Interaction d R) (n : ℕ),
        localGraph W (m'.scale L) n = localGraph W (m.scale L) n := by
  classical
  obtain ⟨C₁, hC₁⟩ := m.bdd
  set S : Set (Torus d 1) :=
    {x | (|m.ζ x| ≤ C₁ ∧ ‖m.ξ x‖ ≤ C₁ ∧ |m.β x| ≤ C₁) ∧ βs ≤ m.β x} with hS
  have hSm : MeasurableSet S := by
    have a1 : MeasurableSet {x | |m.ζ x| ≤ C₁} :=
      measurableSet_le (continuous_abs.measurable.comp m.meas.1) measurable_const
    have a2 : MeasurableSet {x | ‖m.ξ x‖ ≤ C₁} := measurableSet_le m.meas.2.1.norm measurable_const
    have a3 : MeasurableSet {x | |m.β x| ≤ C₁} :=
      measurableSet_le (continuous_abs.measurable.comp m.meas.2.2) measurable_const
    have a4 : MeasurableSet {x | βs ≤ m.β x} := measurableSet_le measurable_const m.meas.2.2
    exact (a1.inter (a2.inter a3)).inter a4
  have hSae : ∀ᵐ x, x ∈ S := by
    filter_upwards [hC₁, m.lower] with x h1 h2
    exact ⟨h1, h2⟩
  set C₀ := max (max C₁ |βs|) 0 with hC₀
  have c1 : C₁ ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have c2 : |βs| ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have c0 : 0 ≤ C₀ := le_max_right _ _
  have pb : ∀ x, |S.piecewise m.ζ (fun _ => 0) x| ≤ C₀ ∧
      ‖S.piecewise m.ξ (fun _ => 0) x‖ ≤ C₀ ∧ |S.piecewise m.β (fun _ => βs) x| ≤ C₀ := by
    intro x
    by_cases hx : x ∈ S
    · simp only [Set.piecewise_eq_of_mem _ _ _ hx]
      exact ⟨hx.1.1.trans c1, hx.1.2.1.trans c1, hx.1.2.2.trans c1⟩
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hx, abs_zero, norm_zero]
      exact ⟨c0, c0, c2⟩
  have lb : ∀ x, βs ≤ S.piecewise m.β (fun _ => βs) x := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]; exact hx.2
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
  set m' : Multipliers d 1 βs :=
    { ζ := S.piecewise m.ζ fun _ => 0
      ξ := S.piecewise m.ξ fun _ => 0
      β := S.piecewise m.β fun _ => βs
      meas := ⟨m.meas.1.piecewise hSm measurable_const, m.meas.2.1.piecewise hSm measurable_const,
        m.meas.2.2.piecewise hSm measurable_const⟩
      bdd := ⟨C₀, ae_of_all _ pb⟩
      lower := ae_of_all _ lb } with hm'
  refine ⟨m', C₀, c0, pb, lb, fun L _ W n => localGraph_congr W ?_ n⟩
  refine C.quasiMeasurePreserving_scaleMap.ae (p := fun x => m'.ζ x = m.ζ x ∧ m'.ξ x = m.ξ x ∧
    m'.β x = m.β x) ?_
  filter_upwards [hSae] with x hx
  exact ⟨Set.piecewise_eq_of_mem S m.ζ (fun _ => 0) hx, Set.piecewise_eq_of_mem S m.ξ (fun _ => 0) hx,
    Set.piecewise_eq_of_mem S m.β (fun _ => βs) hx⟩

/-- Compactly supported functions vanish outside of a ball. -/
theorem exists_radius (f : Cc d) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ x, ρ < ‖x‖ → f.1 x = 0 := by
  obtain ⟨r, hr⟩ := f.2.2.isCompact.isBounded.subset_closedBall (0 : Space d)
  refine ⟨max r 0, le_max_right _ _, fun x hx => ?_⟩
  by_contra h
  have h1 := hr (subset_tsupport f.1 (Function.mem_support.2 h))
  rw [mem_closedBall_zero_iff] at h1
  exact absurd (h1.trans (le_max_left _ _)) (not_le.2 hx)

/-- **One constant for all bounds of a test function.** -/
theorem exists_testB (f : CcSmooth d) : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ A, A₀ ≤ A →
    TestB f A A A ∧ DB f A ∧ ∀ L : ℝ, 2 * (A + 1) < L → InBox L f := by
  obtain ⟨ρ₁, h1, r1⟩ := exists_radius f.toCc
  obtain ⟨ρ₂, h2, r2⟩ := exists_radius f.lap
  choose ρ₃ h3 r3 using fun i => exists_radius (dCc f i)
  obtain ⟨F₁, b1⟩ := Cc_bounded f.toCc
  choose F₂ b2 using fun i => Cc_bounded (dCc f i)
  have F₁0 : 0 ≤ F₁ := (norm_nonneg _).trans (b1 0)
  have F₂0 : ∀ i, 0 ≤ F₂ i := fun i => (norm_nonneg _).trans (b2 i 0)
  have s1 : ∀ i, ρ₃ i ≤ ∑ i, ρ₃ i := fun i =>
    Finset.single_le_sum (fun i _ => h3 i) (Finset.mem_univ i)
  have s2 : ∀ i, F₂ i ≤ ∑ i, F₂ i := fun i =>
    Finset.single_le_sum (fun i _ => F₂0 i) (Finset.mem_univ i)
  have s3 : ∀ i, ‖ccLp (dCc f i)‖ ≤ ∑ i, ‖ccLp (dCc f i)‖ := fun i =>
    Finset.single_le_sum (f := fun i => ‖ccLp (dCc f i)‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ i)
  have t1 : 0 ≤ ∑ i, ρ₃ i := Finset.sum_nonneg fun i _ => h3 i
  have t2 : 0 ≤ ∑ i, F₂ i := Finset.sum_nonneg fun i _ => F₂0 i
  have t3 : 0 ≤ ∑ i, ‖ccLp (dCc f i)‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have t4 := norm_nonneg (ccLp f.toCc)
  refine ⟨ρ₁ + ρ₂ + (∑ i, ρ₃ i) + F₁ + (∑ i, F₂ i) + ‖ccLp f.toCc‖ + ∑ i, ‖ccLp (dCc f i)‖,
    by positivity, fun A hA => ?_⟩
  have n1 : ‖ccLp f.toCc‖ ≤ A := by linarith
  have sup : ∀ {g : Cc d} {ρ : ℝ}, (∀ x, ρ < ‖x‖ → g.1 x = 0) → ρ ≤ A → ∀ L : ℝ,
      2 * (A + 1) < L → Function.support g.1 ⊆ cube d L := by
    intro g ρ hg hρ L hL x hx
    refine mem_cube_of_norm_lt ?_
    have : ‖x‖ ≤ ρ := not_lt.1 fun h => hx (hg x h)
    linarith
  refine ⟨⟨n1, fun x => ⟨(b1 x).trans (by linarith), fun i => (b2 i x).trans
    (by linarith [s2 i])⟩, fun x hx => ⟨r1 x (by linarith), fun i => r3 i x
    (by linarith [s1 i])⟩⟩, ⟨n1, fun i => (s3 i).trans (by linarith)⟩, fun L hL => ⟨sup r1
    (by linarith) L hL, sup r2 (by linarith) L hL, fun i => sup (r3 i) (by linarith [s1 i]) L hL⟩⟩

end NYMomentum.K

end
