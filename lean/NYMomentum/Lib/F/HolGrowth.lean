module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import NYMomentum.Lib.D.Unique
public import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# Entire families with exponential growth, and exponentially approximated functions

`HGrow n X`: the family `X i` is entire on `ℂ^D` with `‖X i z‖ ≤ C e^{C n i}` on every compact set, `C` independent of `i`.
`EApprox N f`: the function `f` on `ℝ^D` is approximated by such a family up to `O(e^{-c N i})`, uniformly on `ℝ^D`.
Together with cor:unique (`NYMomentum.Lib.D.Unique`) this gives `EApprox.eq_zero` (tex 1055-1066 and 1787-1812).
-/

open MeasureTheory Filter Topology Metric

@[expose] public noncomputable section

namespace NYMomentum.F

variable {D : ℕ} {ι κ V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Entire families with exponential growth on compact sets. -/
def HGrow (n : ι → ℝ) (X : ι → EuclideanSpace ℂ (Fin D) → V) : Prop :=
  (∀ i, Differentiable ℂ (X i)) ∧
    ∀ K, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ K, ‖X i z‖ ≤ C * Real.exp (C * n i)

/-- Functions on `ℝ^D` with exponentially good entire approximations. -/
def EApprox (N : ℕ → ℝ) (f : EuclideanSpace ℝ (Fin D) → ℂ) : Prop :=
  ∃ B : ℕ → EuclideanSpace ℂ (Fin D) → ℂ, HGrow N B ∧
    ∃ C c : ℝ, 0 < c ∧ ∀ i y, ‖B i (realPt y) - f y‖ ≤ C * Real.exp (-c * N i)

/-- monotonicity of `C ↦ C e^{C n}` -/
theorem mul_exp_mono {C C' n : ℝ} (hn : 0 ≤ n) (hC : 0 ≤ C) (h : C ≤ C') :
    C * Real.exp (C * n) ≤ C' * Real.exp (C' * n) := by
  have : 0 ≤ C' := hC.trans h
  gcongr

namespace HGrow

variable {n : ι → ℝ} {X Y : ι → EuclideanSpace ℂ (Fin D) → V}

/-- a fixed continuous linear map preserves `HGrow` -/
theorem clm (hn : ∀ i, 0 ≤ n i) (hX : HGrow n X) (L : V →L[ℂ] W) : HGrow n fun i z => L (X i z) := by
  refine ⟨fun i => L.differentiable.comp (hX.1 i), fun K hK => ?_⟩
  obtain ⟨C, hC, h⟩ := hX.2 K hK
  refine ⟨‖L‖ * C + C, by positivity, fun i z hz => ?_⟩
  calc ‖L (X i z)‖ ≤ ‖L‖ * (C * Real.exp (C * n i)) := (L.le_opNorm _).trans (by gcongr; exact h i z hz)
    _ ≤ (‖L‖ * C + C) * Real.exp ((‖L‖ * C + C) * n i) := by
      rw [← mul_assoc]
      have := hn i
      gcongr
      · linarith
      · exact le_add_of_nonneg_left (by positivity)

/-- sums -/
theorem add (hn : ∀ i, 0 ≤ n i) (hX : HGrow n X) (hY : HGrow n Y) : HGrow n fun i z => X i z + Y i z := by
  refine ⟨fun i => (hX.1 i).add (hY.1 i), fun K hK => ?_⟩
  obtain ⟨C, hC, h⟩ := hX.2 K hK
  obtain ⟨C', hC', h'⟩ := hY.2 K hK
  refine ⟨C + C', by positivity, fun i z hz => ?_⟩
  have := hn i
  calc ‖X i z + Y i z‖ ≤ C * Real.exp (C * n i) + C' * Real.exp (C' * n i) :=
        (norm_add_le _ _).trans (add_le_add (h i z hz) (h' i z hz))
    _ ≤ C * Real.exp ((C + C') * n i) + C' * Real.exp ((C + C') * n i) := by gcongr <;> linarith
    _ = _ := by ring

/-- products in a normed algebra -/
theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {X Y : ι → EuclideanSpace ℂ (Fin D) → A}
    (hn : ∀ i, 0 ≤ n i) (hX : HGrow n X) (hY : HGrow n Y) : HGrow n fun i z => X i z * Y i z := by
  refine ⟨fun i => (hX.1 i).mul (hY.1 i), fun K hK => ?_⟩
  obtain ⟨C, hC, h⟩ := hX.2 K hK
  obtain ⟨C', hC', h'⟩ := hY.2 K hK
  refine ⟨C * C' + (C + C'), by positivity, fun i z hz => ?_⟩
  have := hn i
  calc ‖X i z * Y i z‖ ≤ (C * Real.exp (C * n i)) * (C' * Real.exp (C' * n i)) :=
        (norm_mul_le _ _).trans (mul_le_mul (h i z hz) (h' i z hz) (norm_nonneg _) (by positivity))
    _ = (C * C') * Real.exp ((C + C') * n i) := by rw [add_mul, Real.exp_add]; ring
    _ ≤ _ := by
      have h1 : C * C' ≤ C * C' + (C + C') := by linarith
      have h2 : C + C' ≤ C * C' + (C + C') := by linarith [mul_nonneg hC hC']
      have h3 := mul_le_mul_of_nonneg_right h2 this
      exact mul_le_mul h1 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (by positivity)

/-- constant families of moderate growth -/
theorem const {v : ι → V} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖v i‖ ≤ C * Real.exp (C * n i)) :
    HGrow (D := D) n fun i _ => v i :=
  ⟨fun _ => differentiable_const _, fun _ _ => ⟨C, hC, fun i _ _ => h i⟩⟩

/-- reindexing -/
theorem comp_index (hX : HGrow n X) (e : κ → ι) : HGrow (fun k => n (e k)) fun k => X (e k) :=
  ⟨fun k => hX.1 (e k), fun K hK => (hX.2 K hK).imp fun _ h => ⟨h.1, fun k => h.2 (e k)⟩⟩

/-- integration over an auxiliary variable of finite total mass -/
theorem integral {β : Type*} [MeasurableSpace β] {m : Measure β} [IsFiniteMeasure m] {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i)
    {X : ι × β → EuclideanSpace ℂ (Fin D) → ℂ} (hX : HGrow (fun p => n p.1) X)
    (hm : ∀ i z, AEStronglyMeasurable (fun b => X (i, b) z) m) :
    HGrow n fun i z => ∫ b, X (i, b) z ∂m := by
  refine ⟨fun i => ?_, fun K hK => ?_⟩
  · have h1 := TauCeti.analyticOnNhd_integral_of_dominated (μ := m) (F := fun z b => X (i, b) z)
      (s := Set.univ) isOpen_univ (fun z _ => hm i z) (fun z _ => ?_)
      (Eventually.of_forall fun b => (hX.1 (i, b)).differentiableOn)
    · exact fun z => (h1 z trivial).differentiableAt
    · obtain ⟨C, hC, h⟩ := hX.2 (closedBall z 1) (isCompact_closedBall z 1)
      exact ⟨closedBall z 1, closedBall_mem_nhds z one_pos, fun _ => C * Real.exp (C * n i),
        integrable_const _, Eventually.of_forall fun b y hy => h (i, b) y hy⟩
  · obtain ⟨C, hC, h⟩ := hX.2 K hK
    refine ⟨C * m.real Set.univ + C, by positivity, fun i z hz => ?_⟩
    have := hn i
    calc ‖∫ b, X (i, b) z ∂m‖ ≤ C * Real.exp (C * n i) * m.real Set.univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall fun b => h (i, b) z hz)
      _ = C * m.real Set.univ * Real.exp (C * n i) := by ring
      _ ≤ _ := by
        gcongr
        · linarith
        · exact le_add_of_nonneg_left (by positivity)

end HGrow

namespace EApprox

variable {N : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin D) → ℂ}

/-- sums -/
theorem add (hN : ∀ i, 0 ≤ N i) (hf : EApprox N f) (hg : EApprox N g) : EApprox N fun y => f y + g y := by
  obtain ⟨B, hB, C, c, hc, h⟩ := hf
  obtain ⟨B', hB', C', c', hc', h'⟩ := hg
  refine ⟨fun i z => B i z + B' i z, hB.add hN hB', |C| + |C'|, min c c', lt_min hc hc', fun i y => ?_⟩
  have hNi := hN i
  have h1 : Real.exp (-c * N i) ≤ Real.exp (-(min c c') * N i) := by
    gcongr; exact min_le_left _ _
  have h2 : Real.exp (-c' * N i) ≤ Real.exp (-(min c c') * N i) := by
    gcongr; exact min_le_right _ _
  calc ‖B i (realPt y) + B' i (realPt y) - (f y + g y)‖
      = ‖(B i (realPt y) - f y) + (B' i (realPt y) - g y)‖ := by congr 1; ring
    _ ≤ |C| * Real.exp (-c * N i) + |C'| * Real.exp (-c' * N i) :=
        (norm_add_le _ _).trans (add_le_add ((h i y).trans (by gcongr; exact le_abs_self C))
          ((h' i y).trans (by gcongr; exact le_abs_self C')))
    _ ≤ |C| * Real.exp (-(min c c') * N i) + |C'| * Real.exp (-(min c c') * N i) := by gcongr
    _ = _ := by ring

/-- multiples -/
theorem const_mul (hN : ∀ i, 0 ≤ N i) (hf : EApprox N f) (a : ℂ) : EApprox N fun y => a * f y := by
  obtain ⟨B, hB, C, c, hc, h⟩ := hf
  refine ⟨fun i z => a * B i z, hB.clm hN (ContinuousLinearMap.mul ℂ ℂ a), ‖a‖ * C, c, hc, fun i y => ?_⟩
  calc ‖a * B i (realPt y) - a * f y‖ = ‖a‖ * ‖B i (realPt y) - f y‖ := by rw [← mul_sub, norm_mul]
    _ ≤ ‖a‖ * (C * Real.exp (-c * N i)) := by gcongr; exact h i y
    _ = _ := by ring

/-- congruence -/
theorem congr (hf : EApprox N f) (h : ∀ y, g y = f y) : EApprox N g := by
  have : g = f := funext h
  rwa [this]

/-- **Uniqueness** (cor:unique): an exponentially approximated function that vanishes on a ball vanishes identically. -/
theorem eq_zero (hN : Tendsto N atTop atTop) (hf : EApprox N f) (x : EuclideanSpace ℝ (Fin D))
    {r : ℝ} (hr : 0 < r) (h0 : ∀ y ∈ ball x r, f y = 0) : f = 0 := by
  classical
  obtain ⟨B, hB, C, c, hc, h⟩ := hf
  refine NYMomentum.D.unique_sup one_pos (fun K => if hK : IsCompact K then (hB.2 K hK).choose else 0) N hN B
    (fun i => ⟨(hB.1 i).differentiableOn, fun K _ hK z hz => ?_⟩) f (fun K _ => ⟨C, c, hc, fun i y _ => h i y⟩) x hr h0
  simp only [hK, dite_true]
  exact (hB.2 K hK).choose_spec.2 i z hz

end EApprox

end NYMomentum.F

end
