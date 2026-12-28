module

public import NYMomentum.Lib.E.AvgState
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Convergence of the averaged word functionals along a subsequence

The word functionals of density matrices are bounded and equicontinuous in the arguments of the
fields, with respect to the `L²` norm and uniformly in the volume. Since `L²(ℝ^d)` is separable, a
diagonal argument gives a subsequence along which they converge at every word.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ}

/-- A sequence of functions which is dense in the `L²` norm. -/
theorem exists_dense_seq (d : ℕ) :
    ∃ D : ℕ → Cc d, ∀ (f : Cc d) (ε : ℝ), 0 < ε → ∃ n, ‖ccLp f - ccLp (D n)‖ < ε := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let S : Set (OneP d) := Set.range (ccLp (d := d))
  have : Nonempty S := ⟨⟨ccLp ⟨0, continuous_const, HasCompactSupport.zero⟩, ⟨_, rfl⟩⟩⟩
  refine ⟨fun n => (TopologicalSpace.denseSeq S n).2.choose, fun f ε hε => ?_⟩
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq S).exists_dist_lt
    (⟨ccLp f, ⟨f, rfl⟩⟩ : S) hε
  refine ⟨n, ?_⟩
  rw [(TopologicalSpace.denseSeq S n).2.choose_spec, ← dist_eq_norm]
  exact hn

private theorem norm_mul_sub_mul_le' {A : Type*} [NormedRing A] (a a' p p' : A) :
    ‖a * p - a' * p'‖ ≤ ‖a‖ * ‖p - p'‖ + ‖a - a'‖ * ‖p'‖ := by
  have h : a * p - a' * p' = a * (p - p') + (a - a') * p' := by noncomm_ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- Difference of two products of operators. -/
theorem norm_comp_sub_comp_le {L : ℝ} [Fact (0 < L)] (A A' P P' : Op d L) :
    ‖A * P - A' * P'‖ ≤ ‖A‖ * ‖P - P'‖ + ‖A - A'‖ * ‖P'‖ :=
  norm_mul_sub_mul_le' A A' P P'

/-- The norm of a product of operators. -/
theorem norm_op_mul_le {L : ℝ} [Fact (0 < L)] (A P : Op d L) : ‖A * P‖ ≤ ‖A‖ * ‖P‖ :=
  ContinuousLinearMap.opNorm_comp_le A P

/-- The product of the norms of the arguments of a word. -/
@[expose] noncomputable def wnorm (w : Word d) : ℝ := (w.map fun l => ‖ccLp l.2‖).prod

/-- The bound of a word is nonnegative. -/
theorem wnorm_nonneg (w : Word d) : 0 ≤ wnorm w := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
  exact norm_nonneg _

/-- A product of letters is bounded by the product of the norms of the arguments. -/
theorem norm_prod_letterOp_le {L : ℝ} [Fact (0 < L)] (y : Torus d L) (w : Word d) :
    ‖(w.map (letterOp L y)).prod‖ ≤ wnorm w := by
  induction w with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, wnorm, List.map_cons, List.prod_cons]
    refine (norm_op_mul_le (letterOp L y l) _).trans ?_
    refine mul_le_mul ?_ ih (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _)
    rw [letterOp_eq]; exact norm_lett_le y _

/-- `|avgWord w| ≤ ∏ ‖f‖`. -/
theorem norm_avgWord_le {L : ℝ} [Fact (0 < L)] (Γ : DensityMatrix d L) (w : Word d) :
    ‖Γ.avgWord w‖ ≤ wnorm w := by
  rw [avgWord_eq]
  have h := norm_integral_le_of_norm_le_const (μ := nvol d L)
    (f := fun y => st Γ (w.map (letterOp L y)).prod) (C := wnorm w)
    (ae_of_all _ fun y => (norm_st_le Γ _).trans (norm_prod_letterOp_le y w))
  simpa using h

/-- The averaged state of a continuous family is integrable. -/
theorem integrable_st {L : ℝ} [Fact (0 < L)] (Γ : DensityMatrix d L) {X : Torus d L → Op d L}
    (hX : Continuous X) : Integrable (fun y => st Γ (X y)) (nvol d L) :=
  ((st Γ).continuous.comp hX).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Every product of letters is approximated, uniformly in the volume and the translation, by
products of letters with arguments in a dense sequence. -/
theorem exists_word_approx {D : ℕ → Cc d}
    (hD : ∀ (f : Cc d) (ε : ℝ), 0 < ε → ∃ n, ‖ccLp f - ccLp (D n)‖ < ε) (w : Word d) :
    ∀ ε > 0, ∃ v : List (Bool × ℕ), ∀ (L : ℝ) [Fact (0 < L)] (y : Torus d L),
      ‖(w.map (letterOp L y)).prod - ((v.map fun l => (l.1, D l.2)).map (letterOp L y)).prod‖ ≤ ε := by
  induction w with
  | nil => exact fun ε hε => ⟨[], fun L _ y => by
    simp only [List.map_nil, sub_self]
    exact (ContinuousLinearMap.opNorm_zero (E := Fock d L) (F := Fock d L)).trans_le hε.le⟩
  | cons l w ih =>
    intro ε hε
    obtain ⟨v, hv⟩ := ih (ε / (2 * (‖ccLp l.2‖ + 1))) (by positivity)
    set w' : Word d := v.map fun l => (l.1, D l.2) with hw'
    have hB := wnorm_nonneg w'
    obtain ⟨n, hn⟩ := hD l.2 (ε / (2 * (wnorm w' + 1))) (by positivity)
    refine ⟨(l.1, n) :: v, fun L _ y => ?_⟩
    have e : (((l.1, n) :: v).map fun l => ((l.1, D l.2) : Bool × Cc d)) = (l.1, D n) :: w' := rfl
    rw [e, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    set A := letterOp L y l
    set A' := letterOp L y (l.1, D n)
    set P := (w.map (letterOp L y)).prod
    set P' := (w'.map (letterOp L y)).prod
    have h1 : ‖A‖ ≤ ‖ccLp l.2‖ := by
      change ‖letterOp L y l‖ ≤ _
      rw [letterOp_eq]; exact norm_lett_le y _
    have h2 : ‖A - A'‖ ≤ ε / (2 * (wnorm w' + 1)) := by
      change ‖letterOp L y l - letterOp L y (l.1, D n)‖ ≤ _
      rw [letterOp_eq, letterOp_eq]
      exact (norm_lett_sub_le y l.1 _ _).trans hn.le
    have h3 : ‖P'‖ ≤ wnorm w' := norm_prod_letterOp_le y w'
    calc ‖A * P - A' * P'‖ ≤ ‖A‖ * ‖P - P'‖ + ‖A - A'‖ * ‖P'‖ := norm_comp_sub_comp_le A A' P P'
      _ ≤ ‖ccLp l.2‖ * (ε / (2 * (‖ccLp l.2‖ + 1))) + ε / (2 * (wnorm w' + 1)) * wnorm w' := by
          gcongr
          exact hv L y
      _ ≤ ε / 2 + ε / 2 := by
          gcongr
          · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [norm_nonneg (ccLp l.2)]
          · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      _ = ε := by ring

/-- The word functionals are equicontinuous, uniformly in the volume and the state. -/
theorem exists_avgWord_approx {D : ℕ → Cc d}
    (hD : ∀ (f : Cc d) (ε : ℝ), 0 < ε → ∃ n, ‖ccLp f - ccLp (D n)‖ < ε) (w : Word d) :
    ∀ ε > 0, ∃ v : List (Bool × ℕ), ∀ (L : ℝ) [Fact (0 < L)] (Γ : DensityMatrix d L),
      ‖Γ.avgWord w - Γ.avgWord (v.map fun l => (l.1, D l.2))‖ ≤ ε := by
  intro ε hε
  obtain ⟨v, hv⟩ := exists_word_approx hD w ε hε
  refine ⟨v, fun L _ Γ => ?_⟩
  rw [avgWord_eq, avgWord_eq, ← integral_sub (integrable_st Γ (continuous_prod_letterOp _))
    (integrable_st Γ (continuous_prod_letterOp _))]
  have h := norm_integral_le_of_norm_le_const (μ := nvol d L) (C := ε)
    (f := fun y => st Γ (w.map (letterOp L y)).prod -
      st Γ ((v.map fun l => (l.1, D l.2)).map (letterOp L y)).prod)
    (ae_of_all _ fun y => by
      rw [← map_sub]; exact (norm_st_le Γ _).trans (hv L y))
  simpa using h

/-- **Diagonal subsequence.** Finitely or countably many sequences of density matrices have a common
subsequence along which the averaged word functionals converge at every word. -/
theorem exists_subseq_avgWord {κ : Type*} [Countable κ] {Ls : ℕ → ℝ} [∀ j, Fact (0 < Ls j)]
    (Γ : κ → ∀ j, DensityMatrix d (Ls j)) :
    ∃ (s : ℕ → ℕ) (θ : κ → Word d → ℂ), StrictMono s ∧
      ∀ i w, Tendsto (fun j => (Γ i (s j)).avgWord w) atTop (𝓝 (θ i w)) := by
  obtain ⟨D, hD⟩ := exists_dense_seq d
  let W : List (Bool × ℕ) → Word d := fun v => v.map fun l => (l.1, D l.2)
  let x : ℕ → κ × List (Bool × ℕ) → ℂ := fun j p => (Γ p.1 j).avgWord (W p.2)
  have hK : IsCompact (Set.univ.pi fun p : κ × List (Bool × ℕ) =>
      Metric.closedBall (0 : ℂ) (wnorm (W p.2))) :=
    isCompact_univ_pi fun p => isCompact_closedBall _ _
  obtain ⟨z, -, s, hs, hz⟩ := hK.tendsto_subseq (x := x) fun j p _ => by
    simpa using norm_avgWord_le (Γ p.1 j) (W p.2)
  have hz' : ∀ i v, Tendsto (fun j => (Γ i (s j)).avgWord (W v)) atTop (𝓝 (z (i, v))) :=
    fun i v => (tendsto_pi_nhds.1 hz) (i, v)
  have hc : ∀ i w, ∃ θ, Tendsto (fun j => (Γ i (s j)).avgWord w) atTop (𝓝 θ) := by
    intro i w
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨v, hv⟩ := exists_avgWord_approx hD w (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hz' i v).cauchySeq (ε / 4) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hv (Ls (s m)) (Γ i (s m))
    have h2 := hv (Ls (s n)) (Γ i (s n))
    have h3 := hN m hm n hn
    rw [← dist_eq_norm] at h1 h2
    have h4 := dist_triangle4 ((Γ i (s m)).avgWord w) ((Γ i (s m)).avgWord (W v))
      ((Γ i (s n)).avgWord (W v)) ((Γ i (s n)).avgWord w)
    rw [dist_comm ((Γ i (s n)).avgWord (W v))] at h4
    linarith
  choose θ hθ using hc
  exact ⟨s, θ, hs, hθ⟩

end NYMomentum.E

end
