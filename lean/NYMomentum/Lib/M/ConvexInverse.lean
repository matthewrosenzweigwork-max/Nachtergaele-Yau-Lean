module

public import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The inverse of the gradient of a convex function

If a function is convex on the balls in an open set and its partial derivatives determine the point,
then the inverse of the gradient is continuous. This replaces invariance of domain (2445-2447).
-/

open Filter Topology

public section

namespace NYMomentum.M

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A convex function whose partial derivatives vanish at a point is minimal there. -/
theorem le_of_partials_eq_zero {f : E → ℝ} {l₀ : E} {r : ℝ} (hf : ConvexOn ℝ (Metric.ball l₀ r) f)
    (v : ι → E) (hv : ∀ h : E, ∃ a : ι → ℝ, h = ∑ i, a i • v i)
    (hd : ∀ i, HasLineDerivAt ℝ f 0 l₀ (v i)) {y : E} (hy : y ∈ Metric.ball l₀ r) : f l₀ ≤ f y := by
  obtain ⟨a, ha⟩ := hv (l₀ - y)
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hr : 0 < r := Metric.pos_of_mem_ball hy
  have hl0 : l₀ ∈ Metric.ball l₀ r := Metric.mem_ball_self hr
  set A : ℝ → ℝ := fun ε => N⁻¹ * ∑ i, f (l₀ + ε • ((N * a i) • v i)) with hA
  have hA0 : A 0 = f l₀ := by
    simp only [hA, zero_smul, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
    rw [inv_mul_cancel_left₀ hN0.ne']
  have hAd : HasDerivAt A 0 0 := by
    have h1 (i : ι) : HasDerivAt (fun ε : ℝ => f (l₀ + ε • ((N * a i) • v i))) 0 0 := by
      have := (hd i).smul (N * a i)
      rw [smul_zero] at this
      exact this
    have h2 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h1 i).const_mul N⁻¹
    rw [Finset.sum_const_zero, mul_zero] at h2
    exact h2
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, l₀ + ε • ((N * a i) • v i) ∈ Metric.ball l₀ r := by
    refine eventually_all.2 fun i => ?_
    have h1 : Tendsto (fun ε : ℝ => l₀ + ε • ((N * a i) • v i)) (𝓝 0) (𝓝 l₀) := by
      have h2 : Continuous fun ε : ℝ => l₀ + ε • ((N * a i) • v i) := by fun_prop
      simpa using h2.tendsto 0
    exact (h1.eventually (Metric.isOpen_ball.mem_nhds hl0)).filter_mono nhdsWithin_le_nhds
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0, f l₀ - f y ≤ ε⁻¹ • (A (0 + ε) - A 0) := by
    filter_upwards [hmem, self_mem_nhdsWithin] with ε hε hpos
    have hε0 : (0 : ℝ) < ε := hpos
    have h1 : ∑ i, N⁻¹ • (l₀ + ε • ((N * a i) • v i)) = l₀ + ε • (l₀ - y) := by
      simp only [smul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
      congr 1
      · rw [← Nat.cast_smul_eq_nsmul ℝ, ← hN, smul_smul, mul_inv_cancel₀ hN0.ne', one_smul]
      · rw [ha, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, smul_smul, smul_smul]
        congr 1
        field_simp
    have hwsum : ∑ _i : ι, N⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, mul_inv_cancel₀ hN0.ne']
    have h2 := hf.map_sum_le (t := Finset.univ) (w := fun _ : ι => N⁻¹)
      (p := fun i => l₀ + ε • ((N * a i) • v i)) (fun _ _ => (inv_pos.2 hN0).le) hwsum
      fun i _ => hε i
    have hin : l₀ + ε • (l₀ - y) ∈ Metric.ball l₀ r := by
      rw [← h1]
      exact (convex_ball l₀ r).sum_mem (fun _ _ => (inv_pos.2 hN0).le) hwsum fun i _ => hε i
    rw [h1] at h2
    have h3 : ∑ i, N⁻¹ • f (l₀ + ε • ((N * a i) • v i)) = A ε := by
      simp only [hA, smul_eq_mul, Finset.mul_sum]
    rw [h3] at h2
    have hs : 0 < 1 + ε := by linarith
    have h4 := hf.2 hy hin (by positivity : 0 ≤ ε / (1 + ε)) (by positivity : 0 ≤ 1 / (1 + ε))
      (by field_simp; ring)
    have h5 : (ε / (1 + ε)) • y + (1 / (1 + ε)) • (l₀ + ε • (l₀ - y)) = l₀ := by
      have e1 : l₀ + ε • (l₀ - y) = (1 + ε) • l₀ - ε • y := by
        rw [add_smul, one_smul, smul_sub]; abel
      rw [e1, smul_sub, smul_smul, smul_smul, one_div_mul_cancel hs.ne', one_smul,
        div_eq_mul_one_div ε, mul_comm ε]
      abel
    rw [h5, smul_eq_mul, smul_eq_mul] at h4
    have h6 : (1 + ε) * f l₀ ≤ ε * f y + A ε := by
      have h7 := mul_le_mul_of_nonneg_left h4 hs.le
      have h8 : (1 + ε) * (ε / (1 + ε) * f y + 1 / (1 + ε) * f (l₀ + ε • (l₀ - y))) =
          ε * f y + f (l₀ + ε • (l₀ - y)) := by field_simp
      rw [h8] at h7
      linarith
    rw [zero_add, hA0, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hε0]
    linarith
  have h1 := le_of_tendsto_of_tendsto tendsto_const_nhds hAd.tendsto_slope_zero_right hle
  linarith

variable [FiniteDimensional ℝ E]

/-- **Continuity of the inverse of an injective gradient** of a locally convex function. The gradient at
`l` is the functional `p (G l)`, tested on the vectors `v i`. -/
theorem exists_nhds_gradient {F : Type*} [TopologicalSpace F] {ψ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hψ : ∀ l r, Metric.ball l r ⊆ U → ConvexOn ℝ (Metric.ball l r) ψ)
    (v : ι → E) (hv : ∀ h : E, ∃ a : ι → ℝ, h = ∑ i, a i • v i) (p : F → E →L[ℝ] ℝ)
    (hp : Continuous p) (hpi : ∀ η η', (∀ i, p η (v i) = p η' (v i)) → η = η') (G : E → F)
    (hG : ∀ l ∈ U, ∀ i, HasLineDerivAt ℝ ψ (p (G l) (v i)) l (v i)) (hinj : Set.InjOn G U)
    {l₀ : E} (hl₀ : l₀ ∈ U) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ η in 𝓝 (G l₀), ∀ l ∈ U, G l = η → dist l l₀ < r := by
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1 hU l₀ hl₀
  set ρ := min (ρ' / 2) (r / 2) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ1 : ρ < ρ' := (min_le_left _ _).trans_lt (by linarith)
  have hρ2 : ρ < r := (min_le_right _ _).trans_lt (by linarith)
  have hsub : Metric.closedBall l₀ ρ ⊆ Metric.ball l₀ ρ' := Metric.closedBall_subset_ball hρ1
  have hconv := hψ l₀ ρ' hball
  have hcont : ContinuousOn ψ (Metric.closedBall l₀ ρ) :=
    (hconv.continuousOn Metric.isOpen_ball).mono hsub
  -- an interior minimum of `ψ - p η` is a point with gradient `η`
  have hcrit (η : F) (x : E) (hx : x ∈ U) (hmin : IsLocalMin (fun y => ψ y - p η y) x) :
      G x = η := by
    refine hpi _ _ fun i => ?_
    have h1 : HasLineDerivAt ℝ (fun y => ψ y - p η y) (p (G x) (v i) - p η (v i)) x (v i) :=
      HasDerivAt.sub (hG x hx i) ((p η).hasFDerivAt.hasLineDerivAt (v i))
    exact sub_eq_zero.1 (hmin.hasLineDerivAt_eq_zero h1)
  have hφconv : ConvexOn ℝ (Metric.ball l₀ ρ') fun y => ψ y - p (G l₀) y :=
    hconv.sub ((p (G l₀)).toLinearMap.concaveOn (convex_ball l₀ ρ'))
  have hφmin {y : E} (hy : y ∈ Metric.ball l₀ ρ') : ψ l₀ - p (G l₀) l₀ ≤ ψ y - p (G l₀) y := by
    refine le_of_partials_eq_zero hφconv v hv (fun i => ?_) hy
    have h1 : HasLineDerivAt ℝ (fun y => ψ y - p (G l₀) y)
        (p (G l₀) (v i) - p (G l₀) (v i)) l₀ (v i) :=
      HasDerivAt.sub (hG l₀ hl₀ i) ((p (G l₀)).hasFDerivAt.hasLineDerivAt (v i))
    rwa [sub_self] at h1
  have hstrict {y : E} (hy : y ∈ Metric.ball l₀ ρ') (hne : y ≠ l₀) :
      ψ l₀ - p (G l₀) l₀ < ψ y - p (G l₀) y := by
    by_contra! hle
    refine hne (hinj (hball hy) hl₀ (hcrit (G l₀) y (hball hy) ?_))
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with x hx
    exact hle.trans (hφmin hx)
  have hφc : ContinuousOn (fun y => ψ y - p (G l₀) y) (Metric.sphere l₀ ρ) :=
    (hcont.mono Metric.sphere_subset_closedBall).sub (p (G l₀)).continuous.continuousOn
  obtain ⟨m, hm, hms⟩ : ∃ m > 0, ∀ y ∈ Metric.sphere l₀ ρ,
      ψ l₀ - p (G l₀) l₀ + m ≤ ψ y - p (G l₀) y := by
    rcases (Metric.sphere l₀ ρ).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun y hy => by rw [h0] at hy; exact absurd hy (Set.notMem_empty y)⟩
    · obtain ⟨x, hx, hxm⟩ := (isCompact_sphere l₀ ρ).exists_isMinOn h0 hφc
      have h1 := hstrict (hsub (Metric.sphere_subset_closedBall hx))
        (fun h => by rw [h, Metric.mem_sphere, dist_self] at hx; exact hρ.ne hx)
      exact ⟨_, sub_pos.2 h1, fun y hy => by
        have h2 : ψ x - p (G l₀) x ≤ ψ y - p (G l₀) y := hxm hy
        linarith⟩
  have hnear : ∀ᶠ η in 𝓝 (G l₀), ‖p η - p (G l₀)‖ < m / ρ := by
    have h1 := (hp.tendsto (G l₀)).eventually (Metric.ball_mem_nhds _ (div_pos hm hρ))
    filter_upwards [h1] with η hη
    rwa [← dist_eq_norm]
  filter_upwards [hnear] with η hη l hl hlη
  have hχc : ContinuousOn (fun y => ψ y - p η y) (Metric.closedBall l₀ ρ) :=
    hcont.sub (p η).continuous.continuousOn
  obtain ⟨x, hx, hxm⟩ := (isCompact_closedBall l₀ ρ).exists_isMinOn
    ⟨l₀, Metric.mem_closedBall_self hρ.le⟩ hχc
  have hxb : x ∈ Metric.ball l₀ ρ := by
    by_contra h
    have hxs : x ∈ Metric.sphere l₀ ρ := by
      rw [Metric.mem_ball, not_lt] at h
      exact le_antisymm hx h
    have h1 := hms x hxs
    have h2 : ψ x - p η x ≤ ψ l₀ - p η l₀ := hxm (Metric.mem_closedBall_self hρ.le)
    have h3 : |(p η - p (G l₀)) (x - l₀)| ≤ ‖p η - p (G l₀)‖ * ‖x - l₀‖ :=
      (p η - p (G l₀)).le_opNorm _
    rw [← dist_eq_norm x l₀, Metric.mem_sphere.1 hxs] at h3
    have h4 : ‖p η - p (G l₀)‖ * ρ < m := (lt_div_iff₀ hρ).1 hη
    have h5 := (abs_le.1 h3).2
    simp only [sub_apply, map_sub] at h5
    linarith
  have hxU : x ∈ U := hball (hsub hx)
  have h1 := hcrit η x hxU (hxm.isLocalMin (mem_of_superset (Metric.isOpen_ball.mem_nhds hxb)
    Metric.ball_subset_closedBall))
  have h2 : l = x := hinj hl hxU (hlη.trans h1.symm)
  rw [h2]
  exact (Metric.mem_ball.1 hxb).trans hρ2

end NYMomentum.M

end
