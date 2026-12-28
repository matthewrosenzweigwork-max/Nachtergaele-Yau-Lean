module

public import NYMomentum.Defs.KinTerm
public import NYMomentum.Lib.F.MollLimit

/-!
# The terms of the two-particle equation with `a_z Ω`

`Rep S θ`: the word functional `θ` is represented by the state `S`. Then `𝒢 = Q f Ω`, the mollified terms converge to `pairL` and `thirdL`, and
the second halves of `B` and `J` are the conjugates with `f ↔ g` (tex 1654-1671).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace NYMomentum.F

open Shared

variable {d : ℕ} {R : ℝ}

namespace MState

variable {κ : Measure (Space d)} (S : MState κ)

/-- `θ(w) = ⟨Ω, w Ω⟩` for every word `w` -/
def Rep (θ : Word d → ℂ) : Prop :=
  ∀ w : Word d, θ w = ⟪S.Ω, (w.map fun l => if l.1 then S.cr (ft l.2) else S.an (fs l.2)).prod S.Ω⟫_ℂ

variable {S} in
theorem Rep.pairFn_eq {θ : Word d → ℂ} (h : S.Rep θ) (f₁ f₂ g₁ g₂ : Cc d) : pairFn θ f₁ f₂ g₁ g₂ = S.Q ![f₁, f₂, g₁, g₂] S.Ω := by
  rw [pairFn, h]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ite_true, Bool.false_eq_true, ite_false, mul_apply',
    inner_cr]
  rfl

variable {S} in
theorem Rep.six_eq {θ : Word d → ℂ} (h : S.Rep θ) (p f₁ f₂ g₁ g₂ : Cc d) :
    θ [(true, p), (true, g₁), (true, g₂), (false, f₂), (false, f₁), (false, p)] = S.Q ![f₁, f₂, g₁, g₂] (S.an (fs p) S.Ω) := by
  rw [h]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ite_true, Bool.false_eq_true, ite_false, mul_apply',
    inner_cr]
  rfl

/-- exchange of the two arguments of the scalar product -/
theorem conj_Q (a b c e : Cc d) (v : S.H) : conj (S.Q ![a, b, c, e] v) = S.Q ![c, e, a, b] v := inner_conj_symm _ _

/-- the limit of `pairTerm`, (e:xterm) with `a_z Ω` -/
def pairL (W : Interaction d R) [IsFiniteMeasure κ] (f₁ f₂ g₁ g₂ : Cc d) : ℂ :=
  ∫ z : Space d, conj (f₁.1 z) * ⟪S.an (fs g₂) (S.an (fs g₁) S.Ω), S.an (fs (W.mulAt z f₂)) (S.vec z)⟫_ℂ

/-- one term of (e:zterm) with `a_z Ω`; the interaction acts on the `k`-th test function -/
def thirdL (W : Interaction d R) [IsFiniteMeasure κ] (k : Fin 4) (f : Fin 4 → Cc d) : ℂ :=
  ∫ z : Space d, S.Q (Function.update f k (W.mulAt z (f k))) (S.vec z)

theorem continuous_ccLp_update (W : Interaction d R) (k : Fin 4) (f : Fin 4 → Cc d) (l : Fin 4) :
    Continuous fun z => ccLp (Function.update f k (W.mulAt z (f k)) l) := by
  by_cases h : l = k
  · subst h; simp only [Function.update_self]; exact continuous_ccLp_mulAt W (f l)
  · simp only [Function.update_of_ne h]; exact continuous_const

theorem exists_bound_update (W : Interaction d R) (k : Fin 4) (f : Fin 4 → Cc d) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ z l, ‖ccLp (Function.update f k (W.mulAt z (f k)) l)‖ ≤ C) ∧
      ∀ z l, n1 (Function.update f k (W.mulAt z (f k)) l) ≤ C := by
  obtain ⟨B, hB0, hB⟩ := interaction_bdd W
  have h0 : ∀ l, 0 ≤ (1 + B) * (‖ccLp (f l)‖ + n1 (f l)) := fun l =>
    mul_nonneg (by linarith) (add_nonneg (norm_nonneg _) (n1_nonneg _))
  have hs : ∀ l, (1 + B) * (‖ccLp (f l)‖ + n1 (f l)) ≤ ∑ l, (1 + B) * (‖ccLp (f l)‖ + n1 (f l)) := fun l =>
    Finset.single_le_sum (f := fun l => (1 + B) * (‖ccLp (f l)‖ + n1 (f l))) (fun l _ => h0 l) (Finset.mem_univ l)
  refine ⟨_, Finset.sum_nonneg fun l _ => h0 l, fun z l => le_trans ?_ (hs l), fun z l => le_trans ?_ (hs l)⟩
  all_goals
    have e1 := norm_nonneg (ccLp (f l))
    have e2 := n1_nonneg (f l)
    have e3 := mul_nonneg hB0 e1
    have e4 := mul_nonneg hB0 e2
    by_cases h : l = k
    · subst h
      simp only [Function.update_self]
      first
        | exact (norm_ccLp_mulAt_le W hB z (f l)).trans (by nlinarith)
        | exact (n1_mulAt_le W hB z (f l)).trans (by nlinarith)
    · simp only [Function.update_of_ne h]
      nlinarith

theorem Q_eq_zero {f : Fin 4 → Cc d} {k : Fin 4} (h : fs (f k) = 0) (v : S.H) : S.Q f v = 0 := by
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h <;> simp [Q, h]

theorem norm_Q_sub_le {f : Fin 4 → Cc d} {C : ℝ} (hC : 0 ≤ C) (h2 : ∀ k, ‖ccLp (f k)‖ ≤ C) (v v' : S.H) :
    ‖S.Q f v' - S.Q f v‖ ≤ C ^ 4 * (‖v‖ + ‖v'‖) * ‖v - v'‖ := by
  have hb : ∀ k l (ψ : S.H), ‖S.an (fs (f k)) (S.an (fs (f l)) ψ)‖ ≤ C ^ 2 * ‖ψ‖ := by
    intro k l ψ
    refine (S.norm_an_an_le _ _ ψ).trans ?_
    rw [sq, norm_fs, norm_fs]
    gcongr
    exacts [h2 k, h2 l]
  have hd : ∀ k l, ‖S.an (fs (f k)) (S.an (fs (f l)) v) - S.an (fs (f k)) (S.an (fs (f l)) v')‖ ≤ C ^ 2 * ‖v - v'‖ := by
    intro k l
    rw [← map_sub, ← map_sub]; exact hb k l _
  refine (norm_inner_sub_le (hd 3 2) (hd 1 0) (hb 1 0 v) (hb 3 2 v')).trans (le_of_eq ?_)
  ring

variable [IsFiniteMeasure κ]

theorem norm_moll_le (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (z : Space d) :
    ‖S.an (fs (φ.at η z)) S.Ω‖ ≤ √(κ.real Set.univ) + √(mErr κ φ η) := by
  have h := norm_le_norm_add_norm_sub (S.vec z) (S.an (fs (φ.at η z)) S.Ω)
  rwa [S.norm_vec_sub_moll, S.norm_vec] at h

theorem tendsto_sqrt_mErr (κ : Measure (Space d)) [IsFiniteMeasure κ] (φ : Mollifier d) :
    Tendsto (fun η => √(mErr κ φ η)) lη (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_mErr κ φ)
  rwa [Real.sqrt_zero] at h

omit [IsFiniteMeasure κ] in
/-- the integrands of (e:zterm) are continuous with compact support -/
theorem integrable_third (W : Interaction d R) (k : Fin 4) (f : Fin 4 → Cc d) {v : Space d → S.H} (hv : Continuous v) :
    Integrable fun z => S.Q (Function.update f k (W.mulAt z (f k))) (v z) := by
  refine (S.continuous_Q (F := fun z => Function.update f k (W.mulAt z (f k))) (continuous_ccLp_update W k f)
    hv).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_nbhd (R := R) (f k)) fun z hz => ?_)
  exact S.Q_eq_zero (k := k) (by rw [Function.update_self]; exact fs_eq_zero (mulAt_eq_zero W (f k) hz)) _

/-- convergence of one term of `J` -/
theorem tendsto_third (W : Interaction d R) (φ : Mollifier d) (k : Fin 4) (f : Fin 4 → Cc d) :
    Tendsto (fun η => ∫ z, S.Q (Function.update f k (W.mulAt z (f k))) (S.an (fs (φ.at η z)) S.Ω)) lη (𝓝 (S.thirdL W k f)) := by
  obtain ⟨C, hC, h2, -⟩ := exists_bound_update W k f
  have h0 : ∀ z ∉ tsupport (f k).1 + closedBall (0 : Space d) R, ∀ v : S.H,
      S.Q (Function.update f k (W.mulAt z (f k))) v = 0 := fun z hz v =>
    S.Q_eq_zero (k := k) (by rw [Function.update_self]; exact fs_eq_zero (mulAt_eq_zero W (f k) hz)) v
  set ρ := √(κ.real Set.univ)
  have he : Tendsto (fun η => C ^ 4 * (ρ + (ρ + √(mErr κ φ η))) * √(mErr κ φ η)) lη (𝓝 0) := by
    have h := ((((tendsto_sqrt_mErr κ φ).const_add ρ).const_add ρ).const_mul (C ^ 4)).mul (tendsto_sqrt_mErr κ φ)
    simpa using h
  refine tendsto_integral_of_uniform (isCompact_nbhd (R := R) (f k))
    (fun η => S.continuous_Q (F := fun z => Function.update f k (W.mulAt z (f k))) (continuous_ccLp_update W k f)
      (S.continuous_moll φ η))
    (S.continuous_Q (F := fun z => Function.update f k (W.mulAt z (f k))) (continuous_ccLp_update W k f) S.continuous_vec)
    (fun η z hz => h0 z hz _) (fun z hz => h0 z hz _) he fun η z => ?_
  refine (S.norm_Q_sub_le hC (h2 z) _ _).trans ?_
  rw [S.norm_vec_sub_moll, S.norm_vec]
  gcongr
  exact S.norm_moll_le φ η z

variable {S} in
/-- `thirdTerm` converges -/
theorem Rep.tendsto_thirdTerm {θ : Word d → ℂ} (h : S.Rep θ) (W : Interaction d R) (φ : Mollifier d) (f₁ f₂ g₁ g₂ : Cc d) :
    Tendsto (fun η => thirdTerm θ W φ η f₁ f₂ g₁ g₂) lη
      (𝓝 (S.thirdL W 0 ![f₁, f₂, g₁, g₂] + S.thirdL W 1 ![f₁, f₂, g₁, g₂])) := by
  refine ((S.tendsto_third W φ 0 ![f₁, f₂, g₁, g₂]).add (S.tendsto_third W φ 1 ![f₁, f₂, g₁, g₂])).congr fun η => ?_
  rw [← integral_add (S.integrable_third W 0 _ (S.continuous_moll φ η)) (S.integrable_third W 1 _ (S.continuous_moll φ η)),
    thirdTerm]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [h.six_eq]
  congr 2
  · funext l; fin_cases l <;> rfl
  · funext l; fin_cases l <;> rfl

/-- the second half of `J` -/
theorem conj_thirdL (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) :
    conj (S.thirdL W 0 ![g₁, g₂, f₁, f₂] + S.thirdL W 1 ![g₁, g₂, f₁, f₂]) =
      S.thirdL W 2 ![f₁, f₂, g₁, g₂] + S.thirdL W 3 ![f₁, f₂, g₁, g₂] := by
  rw [map_add, thirdL, thirdL, ← integral_conj, ← integral_conj]
  congr 1 <;>
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    first
      | refine (S.conj_Q (W.mulAt z g₁) g₂ f₁ f₂ (S.vec z)).trans ?_
        congr 1; funext l; fin_cases l <;> rfl
      | refine (S.conj_Q g₁ (W.mulAt z g₂) f₁ f₂ (S.vec z)).trans ?_
        congr 1; funext l; fin_cases l <;> rfl

variable {S} in
/-- `pairTerm` converges -/
theorem Rep.tendsto_pairTerm {θ : Word d → ℂ} (h : S.Rep θ) (W : Interaction d R) (φ : Mollifier d) (f₁ f₂ g₁ g₂ : Cc d) :
    Tendsto (fun η => pairTerm θ W φ η f₁ f₂ g₁ g₂) lη (𝓝 (S.pairL W f₁ f₂ g₁ g₂)) := by
  obtain ⟨B, hB0, hB⟩ := interaction_bdd W
  obtain ⟨F, hF⟩ := f₁.2.2.exists_bound_of_continuous f₁.2.1
  set Ψ := S.an (fs g₂) (S.an (fs g₁) S.Ω)
  have hW : Continuous fun z => S.an (fs (W.mulAt z f₂)) := S.an.continuous.comp (continuous_fs_of (continuous_ccLp_mulAt W f₂))
  have hc : ∀ {v : Space d → S.H}, Continuous v → Continuous fun z =>
      conj (f₁.1 z) * ⟪Ψ, S.an (fs (W.mulAt z f₂)) (v z)⟫_ℂ := fun hv =>
    (Complex.continuous_conj.comp f₁.2.1).mul (continuous_const.inner (hW.clm_apply hv))
  have h0 : ∀ z ∉ tsupport f₁.1, ∀ v : S.H, conj (f₁.1 z) * ⟪Ψ, S.an (fs (W.mulAt z f₂)) v⟫_ℂ = 0 := fun z hz v => by
    rw [image_eq_zero_of_notMem_tsupport hz, map_zero, zero_mul]
  have he : Tendsto (fun η => |F| * (‖Ψ‖ * (B * ‖ccLp f₂‖)) * √(mErr κ φ η)) lη (𝓝 0) := by
    simpa using (tendsto_sqrt_mErr κ φ).const_mul (|F| * (‖Ψ‖ * (B * ‖ccLp f₂‖)))
  have e : ∀ η, pairTerm θ W φ η f₁ f₂ g₁ g₂ =
      ∫ z, conj (f₁.1 z) * ⟪Ψ, S.an (fs (W.mulAt z f₂)) (S.an (fs (φ.at η z)) S.Ω)⟫_ℂ := by
    intro η
    rw [pairTerm]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h3 := h.pairFn_eq (φ.at η z) (W.mulAt z f₂) g₁ g₂
    rw [pairFn] at h3
    simp only [h3]; rfl
  simp only [e]
  refine tendsto_integral_of_uniform f₁.2.2.isCompact (fun η => hc (S.continuous_moll φ η)) (hc S.continuous_vec)
    (fun η z hz => h0 z hz _) (fun z hz => h0 z hz _) he fun η z => ?_
  rw [← mul_sub, ← inner_sub_right, ← map_sub, norm_mul, RCLike.norm_conj, mul_assoc]
  refine mul_le_mul ((hF z).trans (le_abs_self F)) ?_ (norm_nonneg _) (abs_nonneg F)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (S.norm_an_apply_le _ _).trans ?_
  rw [norm_fs, norm_sub_rev, S.norm_vec_sub_moll]
  gcongr
  exact norm_ccLp_mulAt_le W hB z f₂

end MState

end NYMomentum.F

end
