module

public import NYMomentum.Lib.C.Peierls
public import NYMomentum.Lib.B.Positivity
public import NYMomentum.Lib.G.Gibbs

/-!
# Eigenbasis of the operator of the local form

The operator of the local form has an orthonormal eigenbasis, and `∑ e^{-t λ_i} < ∞` for every `t > 0`
(2693-2697). The occupation numbers of a canonical state are sums over this basis.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.M

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- An eigenbasis of `K_n`, a lower bound, and the convergence of all partition sums. -/
theorem exists_eigenbasis_localK (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ)
    (hA : IsSelfAdjoint (localK W m n)) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ (sector d L n)) (lam : κ → ℝ) (C₀ : ℝ),
      (∀ k, ∃ hk : b k ∈ (localK W m n).domain, localK W m n ⟨b k, hk⟩ = (lam k : ℂ) • b k) ∧
      (∀ u : (localK W m n).domain, -C₀ * ‖(u : sector d L n)‖ ^ 2 ≤
        RCLike.re ⟪localK W m n u, (u : sector d L n)⟫_ℂ) ∧
      (∀ k, -C₀ ≤ lam k) ∧
      ∀ t : ℝ, 0 < t → ∑' k, ENNReal.ofReal (Real.exp (-(t * lam k))) < ∞ := by
  obtain ⟨C₀, hC₀⟩ := C.exists_localK_lower hβ W m n
  have hcr : (localK W m n).HasCompactResolvent := by
    rw [C.localK_eq_formOp]; exact C.hasCompactResolvent_formOp hβ W m n
  obtain ⟨κ, b, lam, hb⟩ :=
    hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcr
  have key (k : κ) : ∃ S : ℝ, 0 ≤ S ∧
      HasSum (fun K => C.sqMom L K * ‖coeff (b k : L2 d L n) K‖ ^ 2) S ∧ βs / 4 * S - C₀ ≤ lam k := by
    obtain ⟨hk, h⟩ := hb k
    obtain ⟨S, hS, hsum, hle⟩ := hC₀ ⟨b k, hk⟩
    have hn : ‖b k‖ = 1 := b.orthonormal.1 k
    refine ⟨S, hS, hsum, ?_⟩
    rw [h, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K] at hle
    simp only [hn] at hle
    simpa using hle
  refine ⟨κ, b, lam, C₀, hb, fun u => ?_, fun k => ?_, fun t ht => ?_⟩
  · obtain ⟨S, hS, -, h⟩ := hC₀ u
    have : 0 ≤ βs / 4 * S := by positivity
    linarith
  · obtain ⟨S, hS, -, h⟩ := key k
    have : 0 ≤ βs / 4 * S := by positivity
    linarith
  · have h1 (k : κ) : ENNReal.ofReal (Real.exp (-(t * lam k))) ≤
        ENNReal.ofReal (Real.exp (t * C₀)) * ∑' K, ENNReal.ofReal
          (‖coeff (b k : L2 d L n) K‖ ^ 2 * Real.exp (-(t * (βs / 4) * C.sqMom L K))) := by
      obtain ⟨S, hS, hsum, hle⟩ := key k
      have hw : HasSum (fun K => ‖coeff (b k : L2 d L n) K‖ ^ 2) 1 := by
        have h2 := C.hasSum_norm_coeff_sq (b k : L2 d L n)
        rwa [Submodule.norm_coe, b.orthonormal.1 k, one_pow] at h2
      obtain ⟨h3, h4⟩ := C.exp_neg_le_tsum (fun K => sq_nonneg _) hw
        (fun K => C.sqMom_nonneg (L := L) K) hsum (a := t * (βs / 4)) (by positivity)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun K => by positivity) h3,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc Real.exp (-(t * lam k)) ≤ Real.exp (t * C₀) * Real.exp (-(t * (βs / 4) * S)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    refine (tsum_le_tsum h1).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (C.gaussWeight_lt_top b (a := t * (βs / 4)) (by positivity))

/-- A weighted sum of occupation numbers of a wave function. -/
theorem tsum_weight_occupation (w : Mode d → ℝ≥0∞) (ψ : sector d L n) :
    ∑' k : Mode d, w k * ENNReal.ofReal
      (⟪(lp.single 2 n ψ : Fock d L), occupation L k (lp.single 2 n ψ)⟫_ℂ).re =
      ∑' K : Fin n → Mode d, (∑ j, w (K j)) * ENNReal.ofReal (‖coeff (ψ : L2 d L n) K‖ ^ 2) := by
  have h (k : Mode d) : w k * ENNReal.ofReal
      (⟪(lp.single 2 n ψ : Fock d L), occupation L k (lp.single 2 n ψ)⟫_ℂ).re =
      ∑' K : Fin n → Mode d, w k *
        (((Finset.univ.filter fun j => K j = k).card : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (‖coeff (ψ : L2 d L n) K‖ ^ 2) := by
    have hs := B.hasSum_inner_occupation k ψ
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun K => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc]
  rw [tsum_congr h, _root_.tsum_comm]
  refine tsum_congr fun K => ?_
  rw [ENNReal.tsum_mul_right, B.tsum_card_mul]

/-- Weighted sums of the occupation numbers of a canonical state in an eigenbasis. -/
theorem exists_canonical_occupation {A : SectorOps d L} {hA : ∀ n, IsSelfAdjoint (A n)}
    {Γ : DensityMatrix d L} (hΓ : IsCanonical A hA n Γ) {κ : Type*}
    (b : HilbertBasis κ ℂ (sector d L n)) (lam : κ → ℝ) {c : ℝ}
    (hc : ∀ u : (A n).domain, c * ‖(u : sector d L n)‖ ^ 2 ≤
      RCLike.re ⟪A n u, (u : sector d L n)⟫_ℂ)
    (hb : ∀ k, ∃ hk : b k ∈ (A n).domain, A n ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    ∃ z : ℝ, 0 < z ∧ ∀ w : Mode d → ℝ≥0∞, ∑' k, w k * ENNReal.ofReal (Γ.N k) =
      ∑' i, ENNReal.ofReal (z * Real.exp (-lam i)) * ∑' K : Fin n → Mode d,
        (∑ j, w (K j)) * ENNReal.ofReal (‖coeff (b i : L2 d L n) K‖ ^ 2) := by
  obtain ⟨z, B', hz, hB, hbl⟩ := G.block_canonical hΓ
  obtain ⟨_, _, _, hop⟩ := hΓ
  refine ⟨z, hz, fun w => ?_⟩
  have hv (φ χ : sector d L n) : HasSum
      (fun i => ((z * Real.exp (-lam i) : ℝ) : ℂ) * (⟪φ, b i⟫_ℂ * ⟪b i, χ⟫_ℂ))
      ⟪φ, Γ.op (lp.single 2 n χ) n⟫_ℂ := by
    rw [← G.inner_block]
    refine G.hasSum_inner_eigenbasis b (fun i => z * Real.exp (-lam i)) (fun i => ?_) φ χ
    obtain ⟨hk, h⟩ := hb i
    rw [hbl, smul_apply, C.isNegExp_apply_eigenvector (hA n) hc hB hk h, smul_smul,
      ← Complex.ofReal_mul]
  have hN (k : Mode d) : ENNReal.ofReal (Γ.N k) =
      ∑' i, ENNReal.ofReal (z * Real.exp (-lam i)) * ENNReal.ofReal
        (⟪(lp.single 2 n (b i) : Fock d L), occupation L k (lp.single 2 n (b i))⟫_ℂ).re := by
    rw [B.ofReal_N_eq, tsum_eq_single n]
    · exact B.ofReal_trace_compress Γ.pos (by rw [Γ.trace_one]; exact ENNReal.one_ne_top) k _ _
        (fun i => by positivity) hv
    · intro m hm
      have h0 : sectorProj d L {m} ∘L Γ.op ∘L sectorProj d L {m} = 0 := by
        refine ContinuousLinearMap.ext fun Ψ => ?_
        change sectorProj d L {m} (Γ.op (sectorProj d L {m} Ψ)) = 0
        rw [B.sectorProj_singleton, (hop _).2 m hm, lp.single_zero]
      rw [h0]
      simp
  rw [tsum_congr fun k => (congrArg (w k * ·) (hN k)).trans ENNReal.tsum_mul_left.symm,
    _root_.tsum_comm]
  refine tsum_congr fun i => ?_
  rw [← tsum_weight_occupation, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun k => mul_left_comm _ _ _

end NYMomentum.M

end
