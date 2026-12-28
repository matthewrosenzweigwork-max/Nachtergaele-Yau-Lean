module

public import NYMomentum.Lib.J.Stable
public import NYMomentum.Lib.K.Coercive
public import NYMomentum.Lib.L.Bounds
public import NYMomentum.Lib.L.Energy

/-!
# Uniform bounds of the local Gibbs states

(2187-2208): existence of the local Gibbs states in large volumes, and bounds of the density and of the
kinetic energy density at all times, uniform in the volume.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.K

variable {d : ℕ} {R : ℝ}

/-- The kinetic energy at all times in terms of the bounds at time zero. -/
theorem kineticDensity_evolve_le {L βs : ℝ} [Fact (0 < L)] (hβ : 0 < βs) {W θ : Interaction d R}
    (hL : 2 * R < L) {B CΘ c₂ C' : ℝ} (hB : 0 ≤ B) (hCΘ : 0 ≤ CΘ) (hc₂ : 0 < c₂) (hC' : 0 ≤ C')
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j))
    (hP : ∀ (n : ℕ) (ψ : L2 d L n), 0 ≤ pairs θ ψ ∧
      |∫ X, pairPotential W X * ‖ψ X‖ ^ 2| ≤ CΘ * (n * ‖ψ‖ ^ 2 + 2 * pairs θ ψ))
    {m : Multipliers d L βs} {Γ : DensityMatrix d L}
    (G : NYMomentum.L.EigenState (localK W m) Set.univ Γ) (h1 : Γ.density ≤ ENNReal.ofReal C')
    (h2 : Γ.kineticDensity ≤ ENNReal.ofReal C')
    (h3 : Summable fun i => G.p i * (c₂ * pairs θ (G.vec i : L2 d L i.1)))
    (h4 : ∑' i, G.p i * (c₂ * pairs θ (G.vec i : L2 d L i.1)) ≤ C' * L ^ d) (t : ℝ) :
    (Γ.evolve W t).kineticDensity ≤
      ENNReal.ofReal (C' + (CΘ + B) * C' + 2 * CΘ / c₂ * C') := by
  have hL0 : 0 < L := Fact.out
  have hV : 0 < L ^ d := by positivity
  have hV0 : ENNReal.ofReal (L ^ d) ≠ 0 := (ENNReal.ofReal_pos.2 hV).ne'
  refine (ENNReal.mul_le_mul_iff_right hV0 ENNReal.ofReal_ne_top).1 ?_
  refine (G.kinetic_evolve_le_form hβ hL hB hS t).trans ?_
  have p0 := G.p_nonneg
  have k0 : ∀ i : G.Idx, 0 ≤ NYMomentum.L.kin (G.vec i : L2 d L i.1) := fun i =>
    NYMomentum.L.kin_nonneg _
  have q0 : ∀ i : G.Idx, 0 ≤ c₂ * pairs θ (G.vec i : L2 d L i.1) := fun i =>
    mul_nonneg hc₂.le (hP _ _).1
  have hone : ∀ i : G.Idx, ENNReal.ofReal (G.p i * (NYMomentum.L.kin (G.vec i : L2 d L i.1) +
      (∫ X, pairPotential W X * ‖(G.vec i : L2 d L i.1) X‖ ^ 2) + B * i.1)) ≤
      ENNReal.ofReal (G.p i * NYMomentum.L.kin (G.vec i : L2 d L i.1)) +
        ENNReal.ofReal (CΘ + B) * ENNReal.ofReal (G.p i * i.1) +
        ENNReal.ofReal (2 * CΘ / c₂) *
          ENNReal.ofReal (G.p i * (c₂ * pairs θ (G.vec i : L2 d L i.1))) := by
    intro i
    have n0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
    have n1 : ‖(G.vec i : L2 d L i.1)‖ = 1 := (G.b i.1).orthonormal.1 i.2
    have e1 := (le_abs_self _).trans (hP i.1 (G.vec i : L2 d L i.1)).2
    rw [n1, one_pow, mul_one] at e1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (p0 i) (k0 i))
        (mul_nonneg (by positivity) (mul_nonneg (p0 i) n0)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (p0 i) (k0 i))
        (mul_nonneg (by positivity) (mul_nonneg (p0 i) n0)))
        (mul_nonneg (by positivity) (mul_nonneg (p0 i) (q0 i)))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e2 : 2 * CΘ / c₂ * (G.p i * (c₂ * pairs θ (G.vec i : L2 d L i.1))) =
        G.p i * (2 * CΘ * pairs θ (G.vec i : L2 d L i.1)) := by
      field_simp
    rw [e2]
    have e3 := mul_le_mul_of_nonneg_left e1 (p0 i)
    linarith
  refine (tsum_le_tsum hone).trans ?_
  have hq : ∑' i, ENNReal.ofReal (G.p i * (c₂ * pairs θ (G.vec i : L2 d L i.1))) ≤
      ENNReal.ofReal (L ^ d) * ENNReal.ofReal C' := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (p0 i) (q0 i)) h3,
      ← ENNReal.ofReal_mul hV.le, mul_comm (L ^ d)]
    exact ENNReal.ofReal_le_ofReal h4
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← G.density_eq,
    ← G.kineticDensity_eq fun i => G.exists_isMomentum hβ i]
  have c0 : 0 ≤ CΘ + B := by positivity
  have c1 : 0 ≤ 2 * CΘ / c₂ := by positivity
  calc _ ≤ ENNReal.ofReal (L ^ d) * ENNReal.ofReal C' +
        ENNReal.ofReal (CΘ + B) * (ENNReal.ofReal (L ^ d) * ENNReal.ofReal C') +
        ENNReal.ofReal (2 * CΘ / c₂) * (ENNReal.ofReal (L ^ d) * ENNReal.ofReal C') := by
        gcongr
    _ = ENNReal.ofReal (L ^ d) * (ENNReal.ofReal C' + ENNReal.ofReal (CΘ + B) * ENNReal.ofReal C' +
        ENNReal.ofReal (2 * CΘ / c₂) * ENNReal.ofReal C') := by ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_mul c1,
          ← ENNReal.ofReal_add hC' (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]

/-- **Existence and uniform bounds** (2187-2208). -/
theorem exists_uniform (hd : 1 ≤ d) (W : Interaction d R) (D : Decomposition W) {βs : ℝ}
    (hβ : 0 < βs) :
    ∃ εs > 0, 0 < R ∧ ∀ m : Multipliers d 1 βs, ∃ c C : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      ∀ _ : Fact (0 < L), ((m.scale L).variation R < ENNReal.ofReal εs ∨ ∀ x, 0 ≤ W.toFun x) →
        (∃ Γ, IsLocalGibbs hβ W (m.scale L) Γ) ∧
        ∀ Γ : DensityMatrix d L, IsLocalGibbs hβ W (m.scale L) Γ →
          ENNReal.ofReal c ≤ Γ.density ∧ Γ.density ≤ ENNReal.ofReal C ∧
          Γ.kineticDensity ≤ ENNReal.ofReal C ∧
          ∀ t, (Γ.evolve W t).kineticDensity ≤ ENNReal.ofReal C := by
  obtain ⟨θ, εs, c₂, CΘ, hεs, hc₂, hCΘ, hR, hP, hcoer⟩ := exists_coercive hd W D hβ
  refine ⟨εs, hεs, hR, fun m => ?_⟩
  obtain ⟨C₀, hC₀⟩ := NYMomentum.L.exists_bddBy_scale m
  have hbdd : ∀ (L : ℝ) [Fact (0 < L)], NYMomentum.L.BddBy (m.scale L) (max C₀ 0) := fun L _ =>
    (hC₀ L).mono fun x hx => ⟨hx.1.trans (le_max_left _ _), hx.2.1.trans (le_max_left _ _),
      hx.2.2.trans (le_max_left _ _)⟩
  obtain ⟨C₁, -, hK⟩ := hcoer (max C₀ 0) (le_max_right _ _)
  obtain ⟨c, hc, C', L₀, hbd⟩ := NYMomentum.L.localGibbs_bounds hd W hβ (max C₀ 0)
    (half_pos hβ) C₁
  set C₂ := max C' 0 with hC₂
  have hC20 : 0 ≤ C₂ := le_max_right _ _
  have hC' : C' ≤ C₂ := le_max_left _ _
  set B := D.W₁ 0 / 2 with hB
  have hB0 : 0 ≤ B := div_nonneg (posDef_zero_nonneg D) zero_le_two
  set C₃ := C₂ + (CΘ + B) * C₂ + 2 * CΘ / c₂ * C₂ with hC₃
  have h23 : C₂ ≤ C₃ := by
    have h1 : 0 ≤ (CΘ + B) * C₂ := by positivity
    have h2 : 0 ≤ 2 * CΘ / c₂ * C₂ := by positivity
    linarith
  refine ⟨c, C₃, hc, ?_⟩
  filter_upwards [eventually_gt_atTop (2 * R), eventually_ge_atTop L₀] with L hL hL₀ hF hv
  have hL0 : 0 < L := hF.out
  have hco := hK L hL (m.scale L) (hbdd L) hv
  have hq : ∀ (n : ℕ) (ψ : sector d L n), 0 ≤ c₂ * pairs θ (ψ : L2 d L n) := fun n ψ =>
    mul_nonneg hc₂.le (hP L hL n _).1
  refine ⟨NYMomentum.L.exists_localGibbs_of_coercive hd hβ W (m.scale L) (half_pos hβ) hq hco,
    fun Γ hΓ => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hbd L hL₀ (m.scale L) (hbdd L) _ hq hco Γ hΓ
  obtain ⟨G⟩ := NYMomentum.L.exists_eigenState hβ W (m.scale L) hΓ
  obtain ⟨s1, s2⟩ := b4 G
  have d2 := b2.trans (ENNReal.ofReal_le_ofReal hC')
  have d3 := b3.trans (ENNReal.ofReal_le_ofReal hC')
  refine ⟨b1, d2.trans (ENNReal.ofReal_le_ofReal h23), d3.trans (ENNReal.ofReal_le_ofReal h23),
    fun t => ?_⟩
  exact kineticDensity_evolve_le hβ hL hB0 hCΘ hc₂ hC20
    (fun n _ x => NYMomentum.J.stable_of_decomposition W D n x) (hP L hL) G d2 d3 s1
    (s2.trans (mul_le_mul_of_nonneg_right hC' (by positivity))) t

end NYMomentum.K

end
