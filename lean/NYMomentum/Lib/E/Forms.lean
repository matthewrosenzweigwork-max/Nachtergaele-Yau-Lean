module

public import NYMomentum.Lib.A.PropagatorSector
public import NYMomentum.Lib.E.AvgOp
public import NYMomentum.Lib.E.ComparePure
public import NYMomentum.Lib.E.Laplace

/-!
# The commutator with the Hamiltonian as a quadratic form

On the domain of the Hamiltonian of a sector, the commutator of the pair operator with the
Hamiltonian is a bounded quadratic form, the sum of the kinetic term and of the averaged commutator
with the pair potential.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

/-- Averages of bounded quadratic functions are continuous. -/
theorem continuous_avg_form {H : Type*} [NormedAddCommGroup H] {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {q : Y → H → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ ψ, AEStronglyMeasurable (fun t => q t ψ) μ) (hc : ∀ t, Continuous (q t))
    (hb : ∀ t ψ, ‖q t ψ‖ ≤ K * ‖ψ‖ ^ 2) : Continuous fun ψ => ∫ t, q t ψ ∂μ := by
  refine continuous_iff_continuousAt.2 fun ψ₀ => ?_
  refine continuousAt_of_dominated (bound := fun _ => K * (‖ψ₀‖ + 1) ^ 2)
    (Eventually.of_forall hm) ?_ (integrable_const _) (ae_of_all _ fun t => (hc t).continuousAt)
  filter_upwards [Metric.ball_mem_nhds ψ₀ one_pos] with ψ hψ
  refine ae_of_all _ fun t => (hb t ψ).trans ?_
  have h1 : ‖ψ‖ ≤ ‖ψ₀‖ + 1 := by
    have h2 : ‖ψ - ψ₀‖ < 1 := by rwa [← dist_eq_norm, ← Metric.mem_ball]
    have h3 := norm_add_le (ψ - ψ₀) ψ₀
    rw [sub_add_cancel] at h3
    linarith
  gcongr

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ} {m n : ℕ}

/-- `annS` is antilinear. -/
theorem annS_smul (c : ℂ) (f : H1 d L) (ψ : sector d L (n + 1)) :
    annS n (c • f) ψ = conj c • annS n f ψ := by
  refine (A.sectorIncl d L n).injective ?_
  rw [map_smul, A.sectorIncl_apply, A.sectorIncl_apply, ← annihilation_single_succ,
    ← annihilation_single_succ, annihilation_smul]
  rfl

/-- Two annihilation operators on a vector of a sector. -/
theorem GG_single (f₁ f₂ : Cc d) (y : Torus d L) (ψ : sector d L (m + 2)) :
    GG L f₁ f₂ y (lp.single 2 (m + 2) ψ : Fock d L) =
      lp.single 2 m (annS m (tf L f₂ y) (annS (m + 1) (tf L f₁ y) ψ)) := by
  rw [GG, ContinuousLinearMap.comp_apply, fld, fld, annihilation_single_succ,
    annihilation_single_succ]
  rfl

/-- Two annihilation operators depend continuously on the translation. -/
theorem continuous_annS₂ (f₁ f₂ : Cc d) (ψ : sector d L (m + 2)) :
    Continuous fun y : Torus d L => annS m (tf L f₂ y) (annS (m + 1) (tf L f₁ y) ψ) := by
  refine (A.sectorIncl d L m).isometry.isEmbedding.continuous_iff.2 ?_
  have h : Continuous fun y : Torus d L => GG L f₁ f₂ y (lp.single 2 (m + 2) ψ : Fock d L) :=
    ((continuous_fld _).clm_comp (continuous_fld _)).clm_apply continuous_const
  exact h.congr fun y => GG_single f₁ f₂ y ψ

/-- Bound for two annihilation operators. -/
theorem norm_annS₂_le (f₁ f₂ : Cc d) (y : Torus d L) (ψ : sector d L (m + 2)) :
    ‖annS m (tf L f₂ y) (annS (m + 1) (tf L f₁ y) ψ)‖ ≤ ‖ccLp f₂‖ * ‖ccLp f₁‖ * ‖ψ‖ := by
  refine (norm_annS_le _ _).trans ?_
  rw [mul_assoc]
  gcongr
  · exact norm_tf_le f₂ y
  · refine (norm_annS_le _ _).trans ?_
    gcongr
    exact norm_tf_le f₁ y

/-- The integrand of `commAvg`. -/
def commI (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (y : Torus d L) (ψ : sector d L (m + 2)) : ℂ :=
  ⟪annS m (tf L g₂ y) (annS (m + 1) (tf L g₁ y) ψ), commS W (tf L f₁ y) (tf L f₂ y) ψ⟫_ℂ

/-- The integrand of `commAvg` is continuous in the translation. -/
theorem continuous_commI (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (ψ : sector d L (m + 2)) :
    Continuous fun y : Torus d L => commI W f₁ f₂ g₁ g₂ y ψ :=
  (continuous_annS₂ g₁ g₂ ψ).inner ((continuous_annS₂ f₁ f₂ (potS W (m + 2) ψ)).sub
    ((potS W m).continuous.comp (continuous_annS₂ f₁ f₂ ψ)))

/-- The integrand of `commAvg` is continuous in the vector. -/
theorem continuous_commI_right (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (y : Torus d L) :
    Continuous fun ψ : sector d L (m + 2) => commI W f₁ f₂ g₁ g₂ y ψ := by
  unfold commI commS
  fun_prop

/-- The integrand of `commAvg` is a bounded quadratic form. -/
theorem exists_bound_commI (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (L : ℝ) [Fact (0 < L)]
    (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (y : Torus d L) (ψ : sector d L (m + 2)),
      ‖commI W f₁ f₂ g₁ g₂ y ψ‖ ≤ K * ‖ψ‖ ^ 2 := by
  refine ⟨‖ccLp g₂‖ * ‖ccLp g₁‖ * (‖ccLp f₂‖ * ‖ccLp f₁‖ * ‖(potS W (m + 2) :
    sector d L (m + 2) →L[ℂ] sector d L (m + 2))‖ + ‖(potS W m : sector d L m →L[ℂ] sector d L m)‖ *
      (‖ccLp f₂‖ * ‖ccLp f₁‖)), by positivity, fun y ψ => ?_⟩
  have h1 : ‖commS W (tf L f₁ y) (tf L f₂ y) ψ‖ ≤ (‖ccLp f₂‖ * ‖ccLp f₁‖ * ‖(potS W (m + 2) :
      sector d L (m + 2) →L[ℂ] sector d L (m + 2))‖ +
      ‖(potS W m : sector d L m →L[ℂ] sector d L m)‖ * (‖ccLp f₂‖ * ‖ccLp f₁‖)) * ‖ψ‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · refine (norm_annS₂_le f₁ f₂ y _).trans ?_
      rw [mul_assoc (‖ccLp f₂‖ * ‖ccLp f₁‖)]
      gcongr
      exact (potS W (m + 2)).le_opNorm ψ
    · refine ((potS W m).le_opNorm _).trans ?_
      rw [mul_assoc ‖(potS W m : sector d L m →L[ℂ] sector d L m)‖]
      gcongr
      exact norm_annS₂_le f₁ f₂ y ψ
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul (norm_annS₂_le g₁ g₂ y ψ) h1
    (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
  ring

/-- `commAvg` is a bounded continuous quadratic form. -/
theorem commAvg_form (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    Continuous (fun ψ : sector d L (m + 2) => commAvg W f₁ f₂ g₁ g₂ ψ) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : sector d L (m + 2), ‖commAvg W f₁ f₂ g₁ g₂ ψ‖ ≤ K * ‖ψ‖ ^ 2 := by
  obtain ⟨K, hK, hb⟩ := exists_bound_commI W f₁ f₂ g₁ g₂ L m
  refine ⟨continuous_avg_form (nvol d L) hK
    (fun ψ => (continuous_commI W f₁ f₂ g₁ g₂ ψ).aestronglyMeasurable)
    (fun y => continuous_commI_right W f₁ f₂ g₁ g₂ y) hb, K, hK, fun ψ => ?_⟩
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => hb y ψ)).trans ?_
  simp

/-- The commutator with the Hamiltonian as a quadratic form. -/
def bF (W : Interaction d R) (f₁ f₂ g₁ g₂ : CcSmooth d) (ψ : sector d L (m + 2)) : ℂ :=
  ⟪(lp.single 2 (m + 2) ψ : Fock d L), kOp L f₁ f₂ g₁ g₂ (lp.single 2 (m + 2) ψ)⟫_ℂ +
    (commAvg W f₁.toCc f₂.toCc g₁.toCc g₂.toCc ψ -
      conj (commAvg W g₁.toCc g₂.toCc f₁.toCc f₂.toCc ψ))

/-- `bF` is a bounded continuous quadratic form. -/
theorem bF_form (W : Interaction d R) (f₁ f₂ g₁ g₂ : CcSmooth d) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    Continuous (fun ψ : sector d L (m + 2) => bF W f₁ f₂ g₁ g₂ ψ) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : sector d L (m + 2), ‖bF W f₁ f₂ g₁ g₂ ψ‖ ≤ K * ‖ψ‖ ^ 2 := by
  obtain ⟨c1, K1, hK1, h1⟩ := commAvg_form W f₁.toCc f₂.toCc g₁.toCc g₂.toCc L m
  obtain ⟨c2, K2, hK2, h2⟩ := commAvg_form W g₁.toCc g₂.toCc f₁.toCc f₂.toCc L m
  have hs : Continuous fun ψ : sector d L (m + 2) => (lp.single 2 (m + 2) ψ : Fock d L) :=
    (A.sectorIncl d L (m + 2)).continuous
  refine ⟨(hs.inner ((kOp L f₁ f₂ g₁ g₂).continuous.comp hs)).add
    (c1.sub (Complex.continuous_conj.comp c2)),
    ‖kOp L f₁ f₂ g₁ g₂‖ + (K1 + K2), by positivity, fun ψ => ?_⟩
  have hn : ‖(lp.single 2 (m + 2) ψ : Fock d L)‖ = ‖ψ‖ :=
    (A.sectorIncl d L (m + 2)).norm_map ψ
  rw [add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add (h1 ψ) ?_)))
  · refine (norm_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖(lp.single 2 (m + 2) ψ : Fock d L)‖ *
          (‖kOp L f₁ f₂ g₁ g₂‖ * ‖(lp.single 2 (m + 2) ψ : Fock d L)‖) := by
          gcongr; exact (kOp L f₁ f₂ g₁ g₂).le_opNorm _
      _ = _ := by rw [hn]; ring
  · rw [RCLike.norm_conj]; exact h2 ψ

/-- **The commutator with the Hamiltonian** on the domain. -/
theorem comm_eq_bF (W : Interaction d R) (f₁ f₂ g₁ g₂ : CcSmooth d)
    (hs : ∀ f ∈ [f₁, f₂, g₁, g₂], Function.support f.toCc.1 ⊆ cube d L ∧
      Function.support f.lap.1 ⊆ cube d L)
    {ψ φ : sector d L (m + 2)} (h : A.EnergyRel W (kinE L) 1 (ψ : L2 d L (m + 2)) φ) :
    ⟪(lp.single 2 (m + 2) ψ : Fock d L), pOp L f₁.toCc f₂.toCc g₁.toCc g₂.toCc
        (lp.single 2 (m + 2) φ)⟫_ℂ -
      ⟪(lp.single 2 (m + 2) φ : Fock d L), pOp L f₁.toCc f₂.toCc g₁.toCc g₂.toCc
        (lp.single 2 (m + 2) ψ)⟫_ℂ = bF W f₁ f₂ g₁ g₂ ψ := by
  have hK : ∀ f ∈ [f₁, f₂, g₁, g₂], ∀ y : Torus d L,
      IsKin (tf L f.toCc y) ((-(1 / 2) : ℂ) • tf L f.lap y) := fun f hf y =>
    isKin_tf f (hs f hf).1 (hs f hf).2 y
  set Ψ : Fock d L := lp.single 2 (m + 2) ψ
  set Φ : Fock d L := lp.single 2 (m + 2) φ
  have hi : ∀ (a₁ a₂ b₁ b₂ : Cc d) (u v : Fock d L), Integrable
      (fun y => ⟪GG L b₁ b₂ y u, GG L a₁ a₂ y v⟫_ℂ) (nvol d L) := by
    intro a₁ a₂ b₁ b₂ u v
    have hc : ∀ (a b : Cc d) (w : Fock d L), Continuous fun y : Torus d L => GG L a b y w :=
      fun a b w => ((continuous_fld _).clm_comp (continuous_fld _)).clm_apply continuous_const
    exact ((hc b₁ b₂ u).inner (hc a₁ a₂ v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : ∀ a₁ a₂ b₁ b₂ : Cc d, Integrable (fun y => commI W a₁ a₂ b₁ b₂ y ψ) (nvol d L) :=
    fun a₁ a₂ b₁ b₂ => (continuous_commI W a₁ a₂ b₁ b₂ ψ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs1 : ∀ (k : ℕ) (u v : sector d L k), ⟪(lp.single 2 k u : Fock d L), lp.single 2 k v⟫_ℂ =
      ⟪u, v⟫_ℂ := fun k u v => (A.sectorIncl d L k).inner_map_map u v
  have hG : ∀ (a₁ a₂ b₁ b₂ : Cc d) (u v : sector d L (m + 2)) (y : Torus d L),
      ⟪GG L b₁ b₂ y (lp.single 2 (m + 2) u : Fock d L), GG L a₁ a₂ y (lp.single 2 (m + 2) v)⟫_ℂ =
      ⟪annS m (tf L b₂ y) (annS (m + 1) (tf L b₁ y) u),
        annS m (tf L a₂ y) (annS (m + 1) (tf L a₁ y) v)⟫_ℂ := by
    intro a₁ a₂ b₁ b₂ u v y
    rw [GG_single, GG_single, hs1]
  have key : ∀ y : Torus d L,
      ⟪GG L g₁.toCc g₂.toCc y Ψ, GG L f₁.toCc f₂.toCc y Φ⟫_ℂ -
        ⟪GG L g₁.toCc g₂.toCc y Φ, GG L f₁.toCc f₂.toCc y Ψ⟫_ℂ =
      (1 / 2 : ℂ) * (-⟪GG L g₁.toCc g₂.toCc y Ψ, GG L f₁.lap f₂.toCc y Ψ⟫_ℂ
        - ⟪GG L g₁.toCc g₂.toCc y Ψ, GG L f₁.toCc f₂.lap y Ψ⟫_ℂ
        + ⟪GG L g₁.lap g₂.toCc y Ψ, GG L f₁.toCc f₂.toCc y Ψ⟫_ℂ
        + ⟪GG L g₁.toCc g₂.lap y Ψ, GG L f₁.toCc f₂.toCc y Ψ⟫_ℂ) +
      (commI W f₁.toCc f₂.toCc g₁.toCc g₂.toCc y ψ -
        conj (commI W g₁.toCc g₂.toCc f₁.toCc f₂.toCc y ψ)) := by
    intro y
    have h1 := comm_eq W (hK f₁ (by simp) y) (hK f₂ (by simp) y) (hK g₁ (by simp) y)
      (hK g₂ (by simp) y) h
    have hc : conj (-(1 / 2) : ℂ) = -(1 / 2) := by
      rw [map_neg, map_div₀, map_one, Complex.conj_ofNat]
    have hr : ∀ u v : sector d L m, ⟪u, (-(1 / 2) : ℂ) • v⟫_ℂ = -(1 / 2) * ⟪u, v⟫_ℂ :=
      fun u v => inner_smul_right u v _
    have hl : ∀ u v : sector d L m, ⟪(-(1 / 2) : ℂ) • u, v⟫_ℂ = -(1 / 2) * ⟪u, v⟫_ℂ :=
      fun u v => (inner_smul_left u v _).trans (by rw [hc])
    simp only [annS_smul, hc, map_smul, inner_add_left, inner_add_right] at h1
    simp only [hr, hl] at h1
    simp only [Ψ, Φ, hG]
    unfold commI
    linear_combination h1
  rw [inner_pOp, inner_pOp, ← integral_sub (hi _ _ _ _ _ _) (hi _ _ _ _ _ _), bF, kOp]
  rw [show (fun y => ⟪GG L g₁.toCc g₂.toCc y Ψ, GG L f₁.toCc f₂.toCc y Φ⟫_ℂ -
    ⟪GG L g₁.toCc g₂.toCc y Φ, GG L f₁.toCc f₂.toCc y Ψ⟫_ℂ) = _ from funext key]
  have i1 := hi f₁.lap f₂.toCc g₁.toCc g₂.toCc Ψ Ψ
  have i2 := hi f₁.toCc f₂.lap g₁.toCc g₂.toCc Ψ Ψ
  have i3 := hi f₁.toCc f₂.toCc g₁.lap g₂.toCc Ψ Ψ
  have i4 := hi f₁.toCc f₂.toCc g₁.toCc g₂.lap Ψ Ψ
  have j1 := hj f₁.toCc f₂.toCc g₁.toCc g₂.toCc
  have j2 := hj g₁.toCc g₂.toCc f₁.toCc f₂.toCc
  have j3 : Integrable (fun y => conj (commI W g₁.toCc g₂.toCc f₁.toCc f₂.toCc y ψ)) (nvol d L) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp j2
  rw [integral_add (by exact (((i1.neg.sub i2).add i3).add i4).const_mul (1 / 2))
    (by exact j1.sub j3), integral_const_mul, integral_add (by exact (i1.neg.sub i2).add i3) i4,
    integral_add (by exact i1.neg.sub i2) i3, integral_sub (by exact i1.neg) i2, integral_neg,
    integral_sub j1 j3, integral_conj]
  congr 1
  rw [← matF_apply, map_smul, map_add, map_add, map_sub, map_neg, matF_apply, matF_apply,
    matF_apply, matF_apply, inner_pOp, inner_pOp, inner_pOp, inner_pOp, smul_eq_mul]

end NYMomentum.E

end
