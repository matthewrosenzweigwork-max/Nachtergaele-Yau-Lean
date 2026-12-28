module

public import NYMomentum.Lib.J.Variation
public import NYMomentum.Lib.M.ConvexInverse
public import NYMomentum.Lib.M.LogConvex

/-!
# Continuity of the inverse map (2423-2452)

The pressure limit is convex on every ball in its domain, hence the inverse of its injective gradient
is continuous.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {R : ℝ}

/-- The pressure limit is convex on balls. -/
theorem convexOn_pressure (W : Interaction 3 R) {U : Set (ℝ × Space 3 × ℝ)}
    (hpos : ∀ l ∈ U, 0 < l.2.2) (ψ : ℝ × Space 3 × ℝ → ℝ)
    (hψ : ∀ l (hl : l ∈ U), ∀ ε > 0, ∃ L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], L₀ ≤ L → ∃ Z,
      IsPartition W L l.1 l.2.1 (hpos l hl) Z ∧ |(L ^ 3)⁻¹ * Real.log Z - ψ l| < ε)
    (l : ℝ × Space 3 × ℝ) (r : ℝ) (hb : Metric.ball l r ⊆ U) :
    ConvexOn ℝ (Metric.ball l r) ψ := by
  refine ⟨convex_ball l r, fun x hx y hy a b ha hbn hab => ?_⟩
  have hm := convex_ball l r hx hy ha hbn hab
  obtain rfl : b = 1 - a := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨L₁, h1⟩ := hψ x (hb hx) (ε / 2) (by positivity)
  obtain ⟨L₂, h2⟩ := hψ y (hb hy) (ε / 2) (by positivity)
  obtain ⟨L₃, h3⟩ := hψ _ (hb hm) (ε / 2) (by positivity)
  set L : ℝ := max (max L₁ L₂) (max L₃ 1) with hL
  have hL0 : 0 < L := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  have : Fact (0 < L) := ⟨hL0⟩
  obtain ⟨Z₁, hZ₁, e1⟩ := h1 L ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨Z₂, hZ₂, e2⟩ := h2 L ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨Z₃, hZ₃, e3⟩ := h3 L ((le_max_left _ _).trans (le_max_right _ _))
  have h4 := log_partition_convex W _ _ ha (by linarith) rfl _ hZ₁ hZ₂ hZ₃
  have h5 : 0 < (L ^ 3)⁻¹ := by positivity
  have h6 := mul_le_mul_of_nonneg_left h4 h5.le
  have h7 : (L ^ 3)⁻¹ * (a * Real.log Z₁ + (1 - a) * Real.log Z₂) =
      a * ((L ^ 3)⁻¹ * Real.log Z₁) + (1 - a) * ((L ^ 3)⁻¹ * Real.log Z₂) := by ring
  rw [h7] at h6
  have e1' := (abs_lt.1 e1).2
  have e2' := (abs_lt.1 e2).2
  have e3' := (abs_lt.1 e3).1
  have h8 : a * ((L ^ 3)⁻¹ * Real.log Z₁) ≤ a * (ψ x + ε / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have h9 : (1 - a) * ((L ^ 3)⁻¹ * Real.log Z₂) ≤ (1 - a) * (ψ y + ε / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hbn
  rw [smul_eq_mul, smul_eq_mul]
  linarith

/-- The functional `l ↦ η⁰ l⁰ + ⟨η⃗, l⃗⟩ - η⁴ l⁴`. -/
noncomputable def pairing (η : ℝ × Space 3 × ℝ) : ℝ × Space 3 × ℝ →L[ℝ] ℝ :=
  η.1 • ContinuousLinearMap.fst ℝ ℝ (Space 3 × ℝ) +
    (innerSL ℝ η.2.1).comp ((ContinuousLinearMap.fst ℝ (Space 3) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (Space 3 × ℝ))) -
    η.2.2 • (ContinuousLinearMap.snd ℝ (Space 3) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (Space 3 × ℝ))

theorem pairing_apply (η l : ℝ × Space 3 × ℝ) :
    pairing η l = η.1 * l.1 + ⟪η.2.1, l.2.1⟫_ℝ - η.2.2 * l.2.2 := by
  rw [pairing]; rfl

theorem continuous_pairing : Continuous pairing := by
  have h : pairing = fun η : ℝ × Space 3 × ℝ => η.1 • ContinuousLinearMap.fst ℝ ℝ (Space 3 × ℝ) +
    (innerSL ℝ η.2.1).comp ((ContinuousLinearMap.fst ℝ (Space 3) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (Space 3 × ℝ))) -
    η.2.2 • (ContinuousLinearMap.snd ℝ (Space 3) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (Space 3 × ℝ)) := funext fun η => by rw [pairing]
  rw [h]
  have h1 : Continuous fun η : ℝ × Space 3 × ℝ => innerSL ℝ η.2.1 :=
    (innerSL ℝ).continuous.comp (continuous_fst.comp continuous_snd)
  exact ((continuous_fst.smul continuous_const).add (h1.clm_comp continuous_const)).sub
    ((continuous_snd.comp continuous_snd).smul continuous_const)

/-- The five coordinate vectors. -/
noncomputable def cvec : Option (Option (Fin 3)) → ℝ × Space 3 × ℝ
  | none => (1, 0, 0)
  | some none => (0, 0, 1)
  | some (some i) => (0, EuclideanSpace.single i 1, 0)

theorem cvec_span (h : ℝ × Space 3 × ℝ) :
    ∃ a : Option (Option (Fin 3)) → ℝ, h = ∑ i, a i • cvec i := by
  refine ⟨fun o => o.elim h.1 fun o => o.elim h.2.2 fun i => h.2.1.ofLp i, ?_⟩
  simp only [Fintype.sum_option, Option.elim, cvec]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum]
  · ext j
    simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [Prod.snd_sum]

/-- **Continuity of the inverse map** and the resulting multipliers. -/
theorem r_inverse (W : Interaction 3 R) (U : Set (ℝ × Space 3 × ℝ)) (hU : IsOpen U)
    (hpos : ∀ l ∈ U, 0 < l.2.2) (ψ : ℝ × Space 3 × ℝ → ℝ)
    (hψ : ∀ l (hl : l ∈ U), ∀ ε > 0, ∃ L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], L₀ ≤ L → ∃ Z,
      IsPartition W L l.1 l.2.1 (hpos l hl) Z ∧ |(L ^ 3)⁻¹ * Real.log Z - ψ l| < ε)
    (G : ℝ × Space 3 × ℝ → ℝ × Space 3 × ℝ)
    (hG : ∀ l ∈ U, HasLineDerivAt ℝ ψ (G l).1 l (1, 0, 0) ∧
      (∀ i, HasLineDerivAt ℝ ψ ((G l).2.1 i) l (0, EuclideanSpace.single i 1, 0)) ∧
      HasLineDerivAt ℝ ψ (-(G l).2.2) l (0, 0, 1))
    (hinj : Set.InjOn G U) (u : Torus 3 1 → ℝ × Space 3 × ℝ)
    (hu : Continuous u) (huG : ∀ x, u x ∈ G '' U) :
    (∃ g : ℝ × Space 3 × ℝ → ℝ × Space 3 × ℝ, ContinuousOn g (G '' U) ∧ ∀ l ∈ U, g (G l) = l) ∧
    ∃ l : Torus 3 1 → ℝ × Space 3 × ℝ, Continuous l ∧ (∀ x, l x ∈ U ∧ G (l x) = u x) ∧
      ∃ βs > 0, ∃ m : Multipliers 3 1 βs, (∀ x, l x = (m.ζ x, m.ξ x, m.β x)) ∧
        ∀ (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)], Tendsto Ls atTop atTop →
          Tendsto (fun j => (m.scale (Ls j)).variation R) atTop (𝓝 0) := by
  classical
  have hv (η : ℝ × Space 3 × ℝ) : pairing η (cvec none) = η.1 ∧
      (∀ i, pairing η (cvec (some (some i))) = η.2.1 i) ∧ pairing η (cvec (some none)) = -η.2.2 := by
    simp only [pairing_apply, cvec]
    refine ⟨by simp, fun i => ?_, by simp⟩
    simp [EuclideanSpace.inner_single_right]
  have hpi (η η' : ℝ × Space 3 × ℝ) (h : ∀ i, pairing η (cvec i) = pairing η' (cvec i)) :
      η = η' := by
    have h1 := h none
    have h2 := h (some none)
    have h3 := fun i => h (some (some i))
    simp only [(hv _).1] at h1
    simp only [(hv _).2.2, neg_inj] at h2
    simp only [(hv _).2.1] at h3
    exact Prod.ext h1 (Prod.ext (PiLp.ext h3) h2)
  have hG' (l : ℝ × Space 3 × ℝ) (hl : l ∈ U) (i : Option (Option (Fin 3))) :
      HasLineDerivAt ℝ ψ (pairing (G l) (cvec i)) l (cvec i) := by
    obtain ⟨h1, h2, h3⟩ := hG l hl
    rcases i with _ | _ | i
    · rw [(hv _).1]; exact h1
    · rw [(hv _).2.2]; exact h3
    · rw [(hv _).2.1]; exact h2 i
  set g : ℝ × Space 3 × ℝ → ℝ × Space 3 × ℝ := Function.invFunOn G U with hg
  have hgU {η : ℝ × Space 3 × ℝ} (hη : η ∈ G '' U) : g η ∈ U ∧ G (g η) = η :=
    ⟨Function.invFunOn_mem hη, Function.invFunOn_eq hη⟩
  have hgG (l : ℝ × Space 3 × ℝ) (hl : l ∈ U) : g (G l) = l :=
    hinj (hgU ⟨l, hl, rfl⟩).1 hl (hgU ⟨l, hl, rfl⟩).2
  have hgc : ContinuousOn g (G '' U) := by
    rintro _ ⟨l₀, hl₀, rfl⟩
    rw [ContinuousWithinAt, hgG l₀ hl₀, Metric.tendsto_nhds]
    intro r hr
    have h1 := exists_nhds_gradient hU (convexOn_pressure W hpos ψ hψ) cvec cvec_span pairing
      continuous_pairing hpi G hG' hinj hl₀ hr
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with η h2 hη
    exact h2 (g η) (hgU hη).1 (hgU hη).2
  refine ⟨⟨g, hgc, hgG⟩, fun x => g (u x), hgc.comp_continuous hu huG, fun x => hgU (huG x), ?_⟩
  have hlc : Continuous fun x => g (u x) := hgc.comp_continuous hu huG
  have hβc : Continuous fun x => (g (u x)).2.2 := continuous_snd.comp (continuous_snd.comp hlc)
  obtain ⟨x₀, -, hx₀'⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hβc.continuousOn
  have hx₀ (x : Torus 3 1) : (g (u x₀)).2.2 ≤ (g (u x)).2.2 := hx₀' (Set.mem_univ x)
  have hβ0 : 0 < (g (u x₀)).2.2 := hpos _ (hgU (huG x₀)).1
  obtain ⟨C, hC⟩ := (isCompact_range hlc).isBounded.exists_norm_le
  refine ⟨(g (u x₀)).2.2, hβ0, ⟨fun x => (g (u x)).1, fun x => (g (u x)).2.1,
    fun x => (g (u x)).2.2, ⟨(continuous_fst.comp hlc).measurable,
      (continuous_fst.comp (continuous_snd.comp hlc)).measurable, hβc.measurable⟩,
    ⟨C, .of_forall fun x => ?_⟩, .of_forall hx₀⟩, fun x => rfl, fun Ls _ hLs => ?_⟩
  · have h1 := hC _ ⟨x, rfl⟩
    exact ⟨(norm_fst_le (g (u x))).trans h1,
      ((norm_fst_le (g (u x)).2).trans (norm_snd_le (g (u x)))).trans h1,
      ((norm_snd_le (g (u x)).2).trans (norm_snd_le (g (u x)))).trans h1⟩
  · exact J.variation_tendsto_zero _ hβc R Ls hLs

end NYMomentum.M

end
