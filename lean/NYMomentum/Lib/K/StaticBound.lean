module

public import NYMomentum.Lib.E.FiniteVolume
public import NYMomentum.Lib.K.OneVector
public import NYMomentum.Lib.L.State
public import NYMomentum.Support.GraphLocalK

/-!
# The static equation in finite volume

(2351-2378): in a local Gibbs state the left side of the static equation is small, up to the error of
the mollifier, uniformly in the volume.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.K

open B I E Shared

variable {d : ℕ} {βs R : ℝ}

section
variable {L : ℝ} [Fact (0 < L)] {K₀ : SectorOps d L} {S : Set ℕ} {Γ : DensityMatrix d L}

/-- Integrals against the momentum measure as sums over the eigenbasis. -/
theorem tsum_ev_eig (G : NYMomentum.L.EigenState K₀ S Γ) {e : Space d → ℝ} (he : Continuous e) :
    ∑' i : G.Idx, ENNReal.ofReal (G.p i) * E.ev e (lp.single 2 i.1 (G.vec i) : Fock d L) =
      ∫⁻ q, ENNReal.ofReal (e q) ∂Γ.momentumMeasure := by
  rw [lintegral_momentumMeasure _ he]
  simp only [E.ev]
  have h0 : ∀ i : G.Idx, ENNReal.ofReal (G.p i) * (ENNReal.ofReal ((L ^ d)⁻¹) *
      ∑' k : Mode d, ENNReal.ofReal (⟪(lp.single 2 i.1 (G.vec i) : Fock d L),
        occupation L k (lp.single 2 i.1 (G.vec i))⟫_ℂ).re * ENNReal.ofReal (e (momentum L k))) =
      ENNReal.ofReal ((L ^ d)⁻¹) * ∑' k : Mode d, ENNReal.ofReal (G.p i) *
        ENNReal.ofReal (⟪(lp.single 2 i.1 (G.vec i) : Fock d L),
          occupation L k (lp.single 2 i.1 (G.vec i))⟫_ℂ).re * ENNReal.ofReal (e (momentum L k)) := by
    intro i
    rw [mul_left_comm, ← ENNReal.tsum_mul_left]
    simp only [mul_assoc]
  simp only [h0]
  rw [ENNReal.tsum_mul_left, _root_.tsum_comm]
  congr 1
  refine tsum_congr fun k => ?_
  rw [ENNReal.tsum_mul_right]
  congr 1
  have hn : ∀ i : G.Idx, 0 ≤ (⟪(lp.single 2 i.1 (G.vec i) : Fock d L),
      occupation L k (lp.single 2 i.1 (G.vec i))⟫_ℂ).re := by
    intro i
    have h2 : ⟪(lp.single 2 i.1 (G.vec i) : Fock d L),
        occupation L k (lp.single 2 i.1 (G.vec i))⟫_ℂ = ((‖annihilation (pw L k)
          (lp.single 2 i.1 (G.vec i) : Fock d L)‖ ^ 2 : ℝ) : ℂ) := by
      refine (ContinuousLinearMap.adjoint_inner_right _ _ _).trans
        ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (annihilation (pw L k)
          (lp.single 2 i.1 (G.vec i) : Fock d L))).trans ?_)
      norm_cast
    rw [h2, Complex.ofReal_re]
    positivity
  have h1 := Complex.hasSum_re (G.hasSum_trace (occupation L k))
  rw [← st_apply, st_occupation, Complex.ofReal_re] at h1
  simp only [Complex.re_ofReal_mul] at h1
  rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (G.p_nonneg i) (hn i)) h1.summable]
  exact tsum_congr fun i => (ENNReal.ofReal_mul (G.p_nonneg i)).symm

theorem ofReal_three {p k n v : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ k) (hn : 0 ≤ n) (hv : 0 ≤ v) :
    ENNReal.ofReal p * ENNReal.ofReal (1 ^ 2 + v * (n * 1 ^ 2 + 2 * k)) =
      ENNReal.ofReal p + ENNReal.ofReal v * ENNReal.ofReal (p * n) +
        2 * (ENNReal.ofReal v * ENNReal.ofReal (p * k)) := by
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [e2, ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul hv, ← ENNReal.ofReal_mul hv,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hp (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The sizes of the eigenvectors add up to the density and the kinetic energy density. -/
theorem tsum_sz (G : NYMomentum.L.EigenState K₀ S Γ)
    {D : ∀ i : G.Idx, Fin i.1 → Fin d → L2 d L i.1}
    (hD : ∀ i, IsMomentum (G.vec i : L2 d L i.1) (D i)) :
    ∑' i : G.Idx, ENNReal.ofReal (G.p i) * ENNReal.ofReal (sz (G.vec i : L2 d L i.1) (D i)) =
      1 + Γ.density + 2 * Γ.kineticDensity := by
  have hL : 0 < L := Fact.out
  have hV : ENNReal.ofReal ((L ^ d)⁻¹) * ENNReal.ofReal (L ^ d) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hd : Γ.density = ENNReal.ofReal ((L ^ d)⁻¹) * ∑' i : G.Idx, ENNReal.ofReal (G.p i * i.1) := by
    rw [← G.density_eq, ← mul_assoc, hV, one_mul]
  have hk : Γ.kineticDensity = ENNReal.ofReal ((L ^ d)⁻¹) * ∑' i : G.Idx,
      ENNReal.ofReal (G.p i * NYMomentum.L.kin (G.vec i : L2 d L i.1)) := by
    rw [← G.kineticDensity_eq fun i => ⟨D i, hD i⟩, ← mul_assoc, hV, one_mul]
  have h1 : ∑' i : G.Idx, ENNReal.ofReal (G.p i) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg G.p_nonneg G.hasSum_p.summable, G.hasSum_p.tsum_eq,
      ENNReal.ofReal_one]
  have ht : ∀ i : G.Idx, ENNReal.ofReal (G.p i) * ENNReal.ofReal (sz (G.vec i : L2 d L i.1) (D i)) =
      ENNReal.ofReal (G.p i) + ENNReal.ofReal ((L ^ d)⁻¹) * ENNReal.ofReal (G.p i * i.1) +
        2 * (ENNReal.ofReal ((L ^ d)⁻¹) *
          ENNReal.ofReal (G.p i * NYMomentum.L.kin (G.vec i : L2 d L i.1))) := by
    intro i
    have p0 := G.p_nonneg i
    have k0 := NYMomentum.L.kin_nonneg (G.vec i : L2 d L i.1)
    have n1 : ‖(G.vec i : L2 d L i.1)‖ = 1 := (G.b i.1).orthonormal.1 i.2
    have k1 : ∑ j, ∑ l, ‖D i j l‖ ^ 2 = 2 * NYMomentum.L.kin (G.vec i : L2 d L i.1) := by
      rw [NYMomentum.L.kin_eq (hD i)]; ring
    rw [sz, n1, k1]
    generalize NYMomentum.L.kin (G.vec i : L2 d L i.1) = k at k0 ⊢
    exact ofReal_three p0 k0 (Nat.cast_nonneg _) (by positivity)
  rw [tsum_congr ht, _root_.tsum_add, _root_.tsum_add, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, h1, ← hd, ← hk]

end

/-- **The static equation in finite volume** (2351-2378). -/
theorem exists_static_bound (W : Interaction d R) (hR : 0 ≤ R) (hβ : 0 < βs)
    (m : Multipliers d 1 βs) (φ : Mollifier d) (f₁ f₂ g₁ g₂ : CcSmooth d) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (η : {η : ℝ // 0 < η}) (ε : ℝ), 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (_ : Fact (0 < L)) (Γ : DensityMatrix d L)
        (_ : NYMomentum.L.EigenState (localK W (m.scale L)) Set.univ Γ) (δ : ℝ), 0 < δ →
      ‖weakL Γ.avgWord W φ η f₁ f₂ g₁ g₂‖ₑ ≤
        ENNReal.ofReal C₁ * (ENNReal.ofReal δ +
          ∫⁻ p, ENNReal.ofReal (eD φ η δ p) ∂Γ.momentumMeasure) +
        ENNReal.ofReal ε * (1 + Γ.density + 2 * Γ.kineticDensity) := by
  obtain ⟨r₁, -, -, -, hr₁⟩ := E.exists_radius W f₁.toCc f₂.toCc
  obtain ⟨r₂, -, -, -, hr₂⟩ := E.exists_radius W g₁.toCc g₂.toCc
  set r := max r₁ r₂
  have hf := fun (z : Space d) (hz : r ≤ ‖z‖) => hr₁ z ((le_max_left _ _).trans hz)
  have hg := fun (z : Space d) (hz : r ≤ ‖z‖) => hr₂ z ((le_max_right _ _).trans hz)
  obtain ⟨C₁, hC₁, hcmp⟩ := compare_vector W φ f₁ f₂ g₁ g₂ hf hg
  refine ⟨C₁, hC₁, fun η ε hε => ?_⟩
  obtain ⟨L₀, hcmp⟩ := hcmp η
  filter_upwards [eventually_bF_le W hR hβ m f₁ f₂ g₁ g₂ hε, eventually_gt_atTop L₀]
    with L hb hL0 hF Γ G δ hδ
  choose D hD using fun i : G.Idx => G.exists_isMomentum hβ i
  set X := xOp L W φ η f₁ f₂ g₁ g₂ r
  have hsum := G.hasSum_trace X
  rw [← st_apply, st_xOp Γ W φ η f₁ f₂ g₁ g₂ hf hg] at hsum
  -- one eigenvector
  have hone : ∀ i : G.Idx, ‖(G.p i : ℂ) * ⟪(lp.single 2 i.1 (G.vec i) : Fock d L),
      X (lp.single 2 i.1 (G.vec i))⟫_ℂ‖ₑ ≤
      ENNReal.ofReal C₁ * (ENNReal.ofReal δ * ENNReal.ofReal (G.p i) + ENNReal.ofReal (G.p i) *
        E.ev (eD φ η δ) (lp.single 2 i.1 (G.vec i) : Fock d L)) +
      ENNReal.ofReal ε * (ENNReal.ofReal (G.p i) *
        ENNReal.ofReal (sz (G.vec i : L2 d L i.1) (D i))) := by
    intro i
    have p0 := G.p_nonneg i
    have ep : ‖(G.p i : ℂ)‖ₑ = ENNReal.ofReal (G.p i) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg p0]
    rw [eNorm_mul, ep]
    have key : ‖⟪(lp.single 2 i.1 (G.vec i) : Fock d L), X (lp.single 2 i.1 (G.vec i))⟫_ℂ‖ₑ ≤
        ENNReal.ofReal C₁ * (ENNReal.ofReal δ +
          E.ev (eD φ η δ) (lp.single 2 i.1 (G.vec i) : Fock d L)) +
        ENNReal.ofReal ε * ENNReal.ofReal (sz (G.vec i : L2 d L i.1) (D i)) := by
      have hn : ‖G.vec i‖ = 1 := (G.b i.1).orthonormal.1 i.2
      have hgr : (G.vec i, (G.lam i : ℂ) • G.vec i) ∈ localGraph W (m.scale L) i.1 := by
        rw [← graph_localK hβ]; exact G.eig i
      have hDi := hD i
      generalize G.vec i = ψ at hn hgr hDi ⊢
      generalize D i = Dψ at hDi ⊢
      generalize G.lam i = l at hgr
      generalize i.1 = n at ψ Dψ hn hgr hDi ⊢
      by_cases hlow : n < 2
      · rw [xOp_low W φ η f₁ f₂ g₁ g₂ r hlow, eNorm_zero]
        exact zero_le
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hlow)
        have h1 := hcmp L hL0 k ψ δ hδ
        rw [hn, one_pow, ENNReal.ofReal_one, mul_one] at h1
        have h2 := hb hF k ψ l Dψ hgr hDi
        have h3 : ‖bF W f₁ f₂ g₁ g₂ ψ‖ₑ ≤ ENNReal.ofReal ε * ENNReal.ofReal (sz (ψ : L2 d L (k + 2)) Dψ) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hε.le]
          exact ENNReal.ofReal_le_ofReal h2
        have h4 : ⟪(lp.single 2 (k + 2) ψ : Fock d L), X (lp.single 2 (k + 2) ψ)⟫_ℂ =
            (⟪(lp.single 2 (k + 2) ψ : Fock d L), X (lp.single 2 (k + 2) ψ)⟫_ℂ -
              bF W f₁ f₂ g₁ g₂ ψ) + bF W f₁ f₂ g₁ g₂ ψ := (sub_add_cancel _ _).symm
        rw [h4]
        exact (eNorm_add_le _ _).trans (add_le_add h1 h3)
    refine (mul_le_mul_right key _).trans (le_of_eq ?_)
    ring
  have h1 : ∑' i : G.Idx, ENNReal.ofReal (G.p i) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg G.p_nonneg G.hasSum_p.summable, G.hasSum_p.tsum_eq,
      ENNReal.ofReal_one]
  rw [← hsum.tsum_eq]
  refine (eNorm_tsum_le_tsum_eNorm).trans ((_root_.tsum_le_tsum hone).trans (le_of_eq ?_))
  rw [_root_.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, _root_.tsum_add,
    ENNReal.tsum_mul_left, h1, mul_one, tsum_ev_eig G (continuous_eD φ η δ), tsum_sz G hD]

end NYMomentum.K

end
