module

public import NYMomentum.Lib.F.CcFourier

/-!
# Fields in the momentum representation and the vectors `a_x Ω`

`MState κ`: annihilation and creation operators `an u`, `cr u` that are complex linear in the symbol `u ∈ L²(dξ)`, with a vector `Ω` such that
`‖an u Ω‖² = ∫ |u|² dκ`, where `κ ≤ dξ` is finite. The vector `a_x Ω` exists as the limit of the cut-off fields although `e^{2πi ξ·x}` is not in
`L²(dξ)` (tex 1498-1503, 1740-1757). Cutoff errors: (eq:car), (e:thirdcut).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.F

variable {d : ℕ}

/-- Fields as functions of the symbol, with two-point measure `κ`. -/
structure MState (κ : Measure (Space d)) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  Ω : H
  an : Sym d →L[ℂ] (H →L[ℂ] H)
  cr : Sym d →L[ℂ] (H →L[ℂ] H)
  norm_Ω : ‖Ω‖ = 1
  norm_an : ∀ u, ‖an u‖ ≤ ‖u‖
  cr_eq : ∀ u, cr u = (an (star u)).adjoint
  anti : ∀ u v ψ, an u (an v ψ) = -(an v (an u ψ))
  two : ∀ u, ‖an u Ω‖ ^ 2 = ∫ ξ, ‖u ξ‖ ^ 2 ∂κ
  le : κ ≤ volume

attribute [instance] MState.normed MState.inner MState.complete

namespace MState

variable {κ : Measure (Space d)} [IsFiniteMeasure κ] (S : MState κ)

omit [IsFiniteMeasure κ] in
theorem norm_an_apply_le (u : Sym d) (ψ : S.H) : ‖S.an u ψ‖ ≤ ‖u‖ * ‖ψ‖ :=
  ((S.an u).le_opNorm ψ).trans (by gcongr; exact S.norm_an u)

omit [IsFiniteMeasure κ] in
include S in
theorem ae_of_ae {p : Space d → Prop} (h : ∀ᵐ ξ, p ξ) : ∀ᵐ ξ ∂κ, p ξ :=
  (Measure.absolutelyContinuous_of_le S.le).ae_le h

omit [IsFiniteMeasure κ] in
include S in
theorem integrable_sq (u : Sym d) : Integrable (fun ξ => ‖u ξ‖ ^ 2) κ :=
  ((Lp.memLp u).integrable_norm_pow (p := 2) two_ne_zero).mono_measure S.le

/-- mass outside the ball `|ξ| ≤ N` -/
def δ (κ : Measure (Space d)) (N : ℝ) : ℝ := κ.real (KB d N)ᶜ

omit [IsFiniteMeasure κ] in
theorem δ_nonneg (N : ℝ) : 0 ≤ δ κ N := measureReal_nonneg

theorem measurableSet_KB (N : ℝ) : MeasurableSet (KB d N) := isClosed_closedBall.measurableSet

omit [IsFiniteMeasure κ] in
theorem integral_indicator_compl (N : ℝ) (c : ℝ) : ∫ ξ, (KB d N)ᶜ.indicator (fun _ => c) ξ ∂κ = c * δ κ N := by
  rw [integral_indicator_const _ (measurableSet_KB N).compl, smul_eq_mul, mul_comm]; rfl

theorem tendsto_δ : Tendsto (fun n : ℕ => δ κ n) atTop (𝓝 0) := by
  have h : ∀ n : ℕ, ∫ ξ, (KB d n)ᶜ.indicator (fun _ => (1 : ℝ)) ξ ∂κ = δ κ n := fun n => by
    rw [integral_indicator_compl, one_mul]
  simp only [← h]
  rw [← integral_zero (Space d) ℝ (μ := κ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (measurable_const.indicator (measurableSet_KB _).compl).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun ξ => ?_) (Eventually.of_forall fun ξ => ?_)
  · refine (norm_indicator_le_norm_self _ _).trans (by simp)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖ξ‖] with n hn
    rw [Set.indicator_of_notMem]
    exact fun h => h (mem_closedBall_zero_iff.2 hn)

theorem tendsto_sqrt_δ : Tendsto (fun n : ℕ => √(δ κ n)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_δ (κ := κ))
  rwa [Real.sqrt_zero] at h

/-- first line of (eq:car): the cutoff error of a field with bounded symbol -/
theorem norm_an_sub_PN_le (u : Sym d) {c : ℝ} (hc : 0 ≤ c) (hu : ∀ᵐ ξ, ‖u ξ‖ ≤ c) (N : ℝ) :
    ‖S.an (u - PN N u) S.Ω‖ ≤ c * √(δ κ N) := by
  have h1 : ‖S.an (u - PN N u) S.Ω‖ ^ 2 ≤ c ^ 2 * δ κ N := by
    rw [S.two, ← integral_indicator_compl]
    refine integral_mono_ae (S.integrable_sq _) ((integrable_const _).indicator (measurableSet_KB N).compl) ?_
    filter_upwards [S.ae_of_ae hu, S.ae_of_ae (Lp.coeFn_sub u (PN N u)), S.ae_of_ae (coeFn_PN N u)] with ξ h1 h2 h3
    simp only [h2, Pi.sub_apply, h3]
    by_cases hξ : ξ ∈ KB d N
    · rw [Set.indicator_of_mem hξ, sub_self, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hξ)]; simp
    · rw [Set.indicator_of_notMem hξ, sub_zero, Set.indicator_of_mem hξ]; gcongr
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.le_sqrt_of_sq_le h1

/-- `a_x Ω` exists: there is a vector whose distance to `an u Ω` is the `L²(κ)` distance of the symbols. -/
theorem exists_vec (x : Space d) : ∃ v : S.H, ∀ u : Sym d, ‖v - S.an u S.Ω‖ ^ 2 = ∫ ξ, ‖chr x ξ - u ξ‖ ^ 2 ∂κ := by
  have hsub : ∀ u v : Sym d, ‖S.an u S.Ω - S.an v S.Ω‖ ^ 2 = ∫ ξ, ‖u ξ - v ξ‖ ^ 2 ∂κ := by
    intro u v
    rw [← sub_apply, ← map_sub, S.two]
    refine integral_congr_ae ?_
    filter_upwards [S.ae_of_ae (Lp.coeFn_sub u v)] with ξ h
    rw [h, Pi.sub_apply]
  have hcau : CauchySeq fun n : ℕ => S.an (wave (n : ℝ) x) S.Ω := by
    refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => √(δ κ n)) (fun n m N hn hm => ?_) ?_
    · rw [dist_eq_norm]
      refine Real.le_sqrt_of_sq_le ?_
      rw [hsub, ← one_mul (δ κ N), ← integral_indicator_compl]
      refine integral_mono_ae ?_ ((integrable_const _).indicator (measurableSet_KB _).compl) ?_
      · refine (S.integrable_sq (wave (n : ℝ) x - wave (m : ℝ) x)).congr ?_
        filter_upwards [S.ae_of_ae (Lp.coeFn_sub (wave (n : ℝ) x) (wave (m : ℝ) x))] with ξ h
        rw [h, Pi.sub_apply]
      · filter_upwards [S.ae_of_ae (coeFn_wave (n : ℝ) x), S.ae_of_ae (coeFn_wave (m : ℝ) x)] with ξ h1 h2
        simp only [h1, h2]
        by_cases hξ : ξ ∈ KB d (N : ℝ)
        · have h3 : ξ ∈ KB d (n : ℝ) := closedBall_subset_closedBall (Nat.cast_le.2 hn) hξ
          have h4 : ξ ∈ KB d (m : ℝ) := closedBall_subset_closedBall (Nat.cast_le.2 hm) hξ
          rw [Set.indicator_of_mem h3, Set.indicator_of_mem h4, sub_self, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hξ)]; simp
        · rw [Set.indicator_of_mem (s := (KB d (N : ℝ))ᶜ) hξ]
          have h5 : ‖(KB d (n : ℝ)).indicator (chr x) ξ - (KB d (m : ℝ)).indicator (chr x) ξ‖ ≤ 1 := by
            by_cases h3 : ξ ∈ KB d (n : ℝ) <;> by_cases h4 : ξ ∈ KB d (m : ℝ) <;>
              simp [h3, h4, norm_chr]
          exact pow_le_one₀ (norm_nonneg _) h5
    · exact tendsto_sqrt_δ
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨v, fun u => ?_⟩
  have h1 : Tendsto (fun n : ℕ => ‖S.an (wave (n : ℝ) x) S.Ω - S.an u S.Ω‖ ^ 2) atTop (𝓝 (‖v - S.an u S.Ω‖ ^ 2)) :=
    ((hv.sub_const _).norm).pow 2
  refine tendsto_nhds_unique h1 ?_
  simp only [hsub]
  have hb : ∀ n : ℕ, ∀ᵐ ξ ∂κ, ‖‖wave (n : ℝ) x ξ - u ξ‖ ^ 2‖ ≤ 2 + 2 * ‖u ξ‖ ^ 2 := by
    intro n
    filter_upwards [S.ae_of_ae (coeFn_wave (n : ℝ) x)] with ξ h
    have h2 : ‖wave (n : ℝ) x ξ‖ ≤ 1 := by
      rw [h]; exact (norm_indicator_le_norm_self _ _).trans (norm_chr x ξ).le
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h3 := norm_sub_le (wave (n : ℝ) x ξ) (u ξ)
    nlinarith [norm_nonneg (wave (n : ℝ) x ξ - u ξ), norm_nonneg (u ξ), norm_nonneg (wave (n : ℝ) x ξ),
      sq_nonneg (‖wave (n : ℝ) x ξ‖ - ‖u ξ‖)]
  refine tendsto_integral_of_dominated_convergence (fun ξ => 2 + 2 * ‖u ξ‖ ^ 2) (fun n => ?_)
    ((integrable_const _).add ((S.integrable_sq u).const_mul 2)) hb ?_
  · exact ((((Lp.aestronglyMeasurable (wave (n : ℝ) x)).sub (Lp.aestronglyMeasurable u)).norm.pow 2)).mono_measure S.le
  · have hall : ∀ᵐ ξ ∂κ, ∀ n : ℕ, wave (n : ℝ) x ξ = (KB d (n : ℝ)).indicator (chr x) ξ :=
      ae_all_iff.2 fun n => S.ae_of_ae (coeFn_wave (n : ℝ) x)
    filter_upwards [hall] with ξ h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖ξ‖] with n hn
    rw [h n, Set.indicator_of_mem (mem_closedBall_zero_iff.2 hn)]

/-- the vector `a_x Ω`, `x ∈ ℝ^d` -/
def vec (x : Space d) : S.H := (S.exists_vec x).choose

theorem norm_vec_sub_sq (x : Space d) (u : Sym d) : ‖S.vec x - S.an u S.Ω‖ ^ 2 = ∫ ξ, ‖chr x ξ - u ξ‖ ^ 2 ∂κ :=
  (S.exists_vec x).choose_spec u

/-- `‖a_x Ω‖² = κ(ℝ^d)` -/
theorem norm_vec_sq (x : Space d) : ‖S.vec x‖ ^ 2 = κ.real Set.univ := by
  have h := S.norm_vec_sub_sq x 0
  rw [map_zero, zero_apply, sub_zero] at h
  rw [h]
  have h2 : ∀ᵐ ξ ∂κ, ‖chr x ξ - (0 : Sym d) ξ‖ ^ 2 = (1 : ℝ) := by
    filter_upwards [S.ae_of_ae (Lp.coeFn_zero ℂ 2 (volume : Measure (Space d)))] with ξ h
    rw [h, Pi.zero_apply, sub_zero, norm_chr, one_pow]
  rw [integral_congr_ae h2]; simp

theorem norm_vec (x : Space d) : ‖S.vec x‖ = √(κ.real Set.univ) := by
  rw [← S.norm_vec_sq x, Real.sqrt_sq (norm_nonneg _)]

/-- second line of (eq:car) -/
theorem norm_vec_sub_wave (x : Space d) (N : ℝ) : ‖S.vec x - S.an (wave N x) S.Ω‖ = √(δ κ N) := by
  rw [← Real.sqrt_sq (norm_nonneg (S.vec x - S.an (wave N x) S.Ω)), S.norm_vec_sub_sq, ← one_mul (δ κ N),
    ← integral_indicator_compl]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [S.ae_of_ae (coeFn_wave N x)] with ξ h
  rw [h]
  by_cases hξ : ξ ∈ KB d N
  · rw [Set.indicator_of_mem hξ, sub_self, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hξ)]; simp
  · rw [Set.indicator_of_notMem hξ, sub_zero, Set.indicator_of_mem hξ, norm_chr, one_pow]

theorem continuous_vec : Continuous S.vec := by
  refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨n, hn⟩ := ((tendsto_sqrt_δ (κ := κ)).eventually (gt_mem_nhds hε)).exists
  refine ⟨fun x => S.an (wave (n : ℝ) x) S.Ω, ?_, fun x => hεU ?_⟩
  · exact ((ContinuousLinearMap.apply ℂ S.H S.Ω).continuous.comp S.an.continuous).comp (continuous_wave (n : ℝ))
  · rw [dist_eq_norm, S.norm_vec_sub_wave]; exact hn

/-! ### Cutoff errors for products -/

/-- products of two annihilation operators applied to `Ω` (1762-1768) -/
theorem norm_pair_sub_le (u₁ u₂ : Sym d) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (h₁ : ∀ᵐ ξ, ‖u₁ ξ‖ ≤ c₁)
    (h₂ : ∀ᵐ ξ, ‖u₂ ξ‖ ≤ c₂) (N : ℝ) :
    ‖S.an u₂ (S.an u₁ S.Ω) - S.an (PN N u₂) (S.an (PN N u₁) S.Ω)‖ ≤ (‖u₁‖ * c₂ + ‖u₂‖ * c₁) * √(δ κ N) := by
  have e : S.an u₂ (S.an u₁ S.Ω) - S.an (PN N u₂) (S.an (PN N u₁) S.Ω) =
      -(S.an u₁ (S.an (u₂ - PN N u₂) S.Ω)) + S.an (PN N u₂) (S.an (u₁ - PN N u₁) S.Ω) := by
    rw [← S.anti]
    simp only [map_sub, sub_apply]
    abel
  rw [e]
  calc _ ≤ ‖u₁‖ * (c₂ * √(δ κ N)) + ‖u₂‖ * (c₁ * √(δ κ N)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_neg]
          exact (S.norm_an_apply_le _ _).trans (by gcongr; exact S.norm_an_sub_PN_le u₂ hc₂ h₂ N)
        · refine (S.norm_an_apply_le _ _).trans ?_
          gcongr
          · exact norm_PN_le N u₂
          · exact S.norm_an_sub_PN_le u₁ hc₁ h₁ N
    _ = _ := by ring

/-- (e:thirdcut) together with the replacement of `a_z Ω` by the cut-off field -/
theorem norm_third_sub_le (u₁ u₂ w : Sym d) (v : S.H) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : ∀ᵐ ξ, ‖u₁ ξ‖ ≤ c₁) (h₂ : ∀ᵐ ξ, ‖u₂ ξ‖ ≤ c₂) (N : ℝ) :
    ‖S.an u₂ (S.an u₁ v) - S.an (PN N u₂) (S.an (PN N u₁) (S.an w S.Ω))‖ ≤
      ‖u₂‖ * ‖u₁‖ * ‖v - S.an w S.Ω‖ + ‖w‖ * (‖u₁‖ * c₂ + ‖u₂‖ * c₁) * √(δ κ N) := by
  have e : S.an u₂ (S.an u₁ v) - S.an (PN N u₂) (S.an (PN N u₁) (S.an w S.Ω)) =
      S.an u₂ (S.an u₁ (v - S.an w S.Ω)) +
        (S.an u₁ (S.an w (S.an (u₂ - PN N u₂) S.Ω)) + -(S.an (PN N u₂) (S.an w (S.an (u₁ - PN N u₁) S.Ω)))) := by
    have e1 : S.an u₁ (S.an w (S.an (u₂ - PN N u₂) S.Ω)) = S.an (u₂ - PN N u₂) (S.an u₁ (S.an w S.Ω)) := by
      rw [S.anti w, map_neg, S.anti u₁, neg_neg]
    have e2 : -(S.an (PN N u₂) (S.an w (S.an (u₁ - PN N u₁) S.Ω))) =
        S.an (PN N u₂) (S.an (u₁ - PN N u₁) (S.an w S.Ω)) := by
      rw [S.anti w, map_neg, neg_neg]
    rw [e1, e2]
    simp only [map_sub, sub_apply]
    abel
  rw [e]
  calc _ ≤ ‖u₂‖ * (‖u₁‖ * ‖v - S.an w S.Ω‖) + (‖u₁‖ * (‖w‖ * (c₂ * √(δ κ N))) + ‖u₂‖ * (‖w‖ * (c₁ * √(δ κ N)))) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
        · exact (S.norm_an_apply_le _ _).trans (by gcongr; exact S.norm_an_apply_le _ _)
        · refine (S.norm_an_apply_le _ _).trans ?_
          gcongr
          exact (S.norm_an_apply_le _ _).trans (by gcongr; exact S.norm_an_sub_PN_le u₂ hc₂ h₂ N)
        · rw [norm_neg]
          refine (S.norm_an_apply_le _ _).trans ?_
          gcongr
          · exact norm_PN_le N u₂
          · exact (S.norm_an_apply_le _ _).trans (by gcongr; exact S.norm_an_sub_PN_le u₁ hc₁ h₁ N)
    _ = _ := by ring

omit [IsFiniteMeasure κ] in
theorem norm_an_an_le (u₁ u₂ : Sym d) (v : S.H) : ‖S.an u₂ (S.an u₁ v)‖ ≤ ‖u₂‖ * ‖u₁‖ * ‖v‖ := by
  rw [mul_assoc]
  exact (S.norm_an_apply_le _ _).trans (by gcongr; exact S.norm_an_apply_le _ _)

omit [IsFiniteMeasure κ] in
/-- creation operators are adjoints: moving two of them to the other side -/
theorem inner_cr (u : Sym d) (φ ψ : S.H) : ⟪φ, S.cr u ψ⟫_ℂ = ⟪S.an (star u) φ, ψ⟫_ℂ := by
  rw [S.cr_eq, ContinuousLinearMap.adjoint_inner_right]

end MState

end NYMomentum.F

end
