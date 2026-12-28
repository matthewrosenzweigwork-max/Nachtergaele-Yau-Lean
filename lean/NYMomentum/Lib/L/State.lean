module

public import NYMomentum.Defs.DensityMatrixDensity
public import NYMomentum.Defs.DensityMatrixKineticDensity
public import NYMomentum.Lib.B.SectorTrace
public import NYMomentum.Lib.B.FourierNorm
public import NYMomentum.Lib.E.TwoPoint
public import NYMomentum.Lib.I.Kms
public import NYMomentum.Lib.L.Homog

/-!
# The joint eigenbasis of a Gibbs state and its exponent (tex 1962-1964, 2042-2046)

The exponent has compact resolvent in every sector. In an eigenbasis the state is diagonal, and traces,
density and kinetic energy density are sums over the eigenbasis.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.L

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- Bases of the sectors form a basis of Fock space. -/
theorem exists_fockBasis_of {κ : ℕ → Type} (c : ∀ m, HilbertBasis (κ m) ℂ (sector d L m)) :
    ∃ b : HilbertBasis (Σ m, κ m) ℂ (Fock d L), ∀ i, b i = lp.single 2 i.1 (c i.1 i.2) := by
  have ho : Orthonormal ℂ fun i : Σ m, κ m => (lp.single 2 i.1 (c i.1 i.2) : Fock d L) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [lp.norm_single (by simp)]
      exact (c i.1).orthonormal.1 i.2
    · obtain ⟨m, i⟩ := i
      obtain ⟨m', j⟩ := j
      rw [inner_single]
      by_cases h : m = m'
      · subst h
        rw [lp.single_apply_self]
        refine (c m).orthonormal.2 fun h => hij ?_
        change i = j at h
        rw [h]
      · rw [lp.single_apply_ne _ _ _ h, inner_zero_right]
  have hb : (Submodule.span ℂ (Set.range fun i : Σ m, κ m =>
      (lp.single 2 i.1 (c i.1 i.2) : Fock d L)))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun Ψ hΨ => lp.ext (funext fun m => ?_)
    rw [Submodule.mem_orthogonal] at hΨ
    refine (c m).repr.injective (lp.ext (funext fun i => ?_))
    have h := hΨ _ (Submodule.subset_span ⟨⟨m, i⟩, rfl⟩)
    rw [inner_single] at h
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
    exact h.trans (inner_zero_right _).symm
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot ho hb, fun i => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- An operator which is diagonal on one sector vector. -/
theorem op_single_of {T : Fock d L →L[ℂ] Fock d L} {ψ : sector d L n} {c : ℂ}
    (h1 : T (lp.single 2 n ψ) n = c • ψ) (h2 : ∀ k ≠ n, T (lp.single 2 n ψ) k = 0) :
    T (lp.single 2 n ψ) = c • (lp.single 2 n ψ : Fock d L) := by
  refine lp.ext (funext fun k => ?_)
  rw [FunLike.coe_smul, Pi.smul_apply]
  by_cases hk : k = n
  · subst hk; rw [h1, lp.single_apply_self]
  · rw [h2 k hk, lp.single_apply_ne _ _ _ hk, smul_zero]

/-- An eigenbasis of the exponent, with its graph, and the trace of `e^{-K_n}` in it. -/
theorem exists_eigenbases (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) :
    ∃ (κ : ℕ → Type) (b : ∀ n, HilbertBasis (κ n) ℂ (sector d L n)) (lam : (Σ n, κ n) → ℝ),
      (∀ i : Σ n, κ n, (b i.1 i.2, (lam i : ℂ) • b i.1 i.2) ∈ (localK W m i.1).graph) ∧
      ∀ (n : ℕ) (B : sector d L n →L[ℂ] sector d L n), IsNegExp _ (isSelfAdjoint_localK hβ W m n) B →
        (∀ k, B (b n k) = ((Real.exp (-lam ⟨n, k⟩) : ℝ) : ℂ) • b n k) ∧
        B.positiveTrace = ∑' k, ENNReal.ofReal (Real.exp (-lam ⟨n, k⟩)) := by
  choose κ b lam hb using I.exists_eigenbasis (d := d) (L := L) hβ W m
  refine ⟨κ, b, fun i => lam i.1 i.2, fun i => ?_, fun n B hB => ?_⟩
  · obtain ⟨hk, h⟩ := hb i.1 i.2
    exact (LinearPMap.mem_graph_iff _).2 ⟨⟨_, hk⟩, rfl, h⟩
  · obtain ⟨c, hc⟩ := I.exists_lower hβ W m n
    refine ⟨fun k => ?_, C.positiveTrace_isNegExp _ hc hB (b n) (lam n) (hb n)⟩
    obtain ⟨hk, h⟩ := hb n k
    exact C.isNegExp_apply_eigenvector _ hc hB hk h

/-- A density matrix is not the zero operator. -/
theorem op_ne_zero (Γ : DensityMatrix d L) : Γ.op ≠ 0 := by
  intro h1
  have h2 := Γ.trace_one
  rw [h1, ContinuousLinearMap.positiveTrace_zero] at h2
  exact zero_ne_one h2

/-- The eigenbasis of a grand-canonical state. -/
theorem exists_eigenState (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs)
    {Γ : DensityMatrix d L} (h : IsLocalGibbs hβ W m Γ) :
    Nonempty (EigenState (localK W m) Set.univ Γ) := by
  obtain ⟨B, hB, hZ, hΓ⟩ := h
  obtain ⟨κ, b, lam, hgr, hbB⟩ := exists_eigenbases hβ W m
  have hE : ∑' n, (B n).positiveTrace = ∑' i : Σ n, κ n, ENNReal.ofReal (Real.exp (-lam i)) := by
    rw [tsum_sigma fun (n : ℕ) (k : κ n) => ENNReal.ofReal (Real.exp (-lam ⟨n, k⟩))]
    exact tsum_congr fun n => (hbB n _ (hB n)).2
  have hZ0 : 0 < (∑' n, (B n).positiveTrace).toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 => op_ne_zero Γ ?_
    refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun k => ?_)
    rw [hΓ, ← h0, inv_zero, Complex.ofReal_zero, zero_smul]
    rfl
  have hs : HasSum (fun i => Real.exp (-lam i)) (∑' n, (B n).positiveTrace).toReal := by
    have h1 : ∑' i, ENNReal.ofReal (Real.exp (-lam i)) ≠ ∞ := hE ▸ hZ
    have h2 := (ENNReal.summable_toReal h1).hasSum
    rw [← ENNReal.tsum_toReal_eq fun i => ENNReal.ofReal_ne_top, ← hE] at h2
    exact h2.congr_fun fun i => (ENNReal.toReal_ofReal (Real.exp_pos _).le).symm
  refine ⟨⟨κ, b, lam, hgr, _, hZ0, fun i => Real.exp (-lam i) / (∑' n, (B n).positiveTrace).toReal,
    fun _ _ => rfl, fun i hi => absurd (Set.mem_univ _) hi, ?_, fun i => ?_⟩⟩
  · have := hs.div_const (∑' n, (B n).positiveTrace).toReal
    rwa [div_self hZ0.ne'] at this
  · refine op_single_of ?_ fun k hk => ?_
    · rw [hΓ, lp.single_apply_self, (hbB i.1 _ (hB i.1)).1 i.2, smul_smul, ← Complex.ofReal_mul,
        inv_mul_eq_div]
    · rw [hΓ, lp.single_apply_ne _ _ _ hk, map_zero, smul_zero]

/-- The eigenbasis of a canonical state. -/
theorem exists_eigenState_canonical (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs)
    {N : ℕ} {Γ : DensityMatrix d L}
    (h : IsCanonical (localK W m) (isSelfAdjoint_localK hβ W m) N Γ) :
    Nonempty (EigenState (localK W m) {N} Γ) := by
  classical
  obtain ⟨B, hB, hZ, hΓ⟩ := h
  obtain ⟨κ, b, lam, hgr, hbB⟩ := exists_eigenbases hβ W m
  have hE := (hbB N B hB).2
  have hZ0 : 0 < B.positiveTrace.toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 => op_ne_zero Γ ?_
    refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun k => ?_)
    by_cases hk : k = N
    · subst hk
      rw [(hΓ Ψ).1, ← h0, inv_zero, Complex.ofReal_zero, zero_smul]
      rfl
    · rw [(hΓ Ψ).2 k hk]
      rfl
  have hs : HasSum (fun k => Real.exp (-lam ⟨N, k⟩)) B.positiveTrace.toReal := by
    have h1 : ∑' k, ENNReal.ofReal (Real.exp (-lam ⟨N, k⟩)) ≠ ∞ := hE ▸ hZ
    have h2 := (ENNReal.summable_toReal h1).hasSum
    rw [← ENNReal.tsum_toReal_eq fun i => ENNReal.ofReal_ne_top, ← hE] at h2
    exact h2.congr_fun fun i => (ENNReal.toReal_ofReal (Real.exp_pos _).le).symm
  refine ⟨⟨κ, b, lam, hgr, _, hZ0,
    fun i => if i.1 = N then Real.exp (-lam i) / B.positiveTrace.toReal else 0,
    fun i hi => ite_eq_left hi, fun i hi => ite_eq_right hi, ?_, fun i => ?_⟩⟩
  · have h3 := hs.div_const B.positiveTrace.toReal
    rw [div_self hZ0.ne'] at h3
    refine (sigma_mk_injective (i := N)).hasSum_iff (fun i hi => ?_) |>.1 ?_
    · refine ite_eq_right fun h => hi ?_
      obtain ⟨m, k⟩ := i
      change m = N at h
      subst h
      exact ⟨k, rfl⟩
    · exact h3.congr_fun fun k => ite_eq_left rfl
  · by_cases hi : i.1 = N
    · obtain ⟨m, k⟩ := i
      change m = N at hi
      subst hi
      refine op_single_of ?_ fun k' hk => (hΓ _).2 k' hk
      rw [(hΓ _).1, lp.single_apply_self, (hbB m B hB).1 k, smul_smul, ← Complex.ofReal_mul,
        inv_mul_eq_div, ite_eq_left rfl]
    · rw [ite_eq_right hi]
      refine op_single_of ?_ fun k' hk => ?_
      · rw [(hΓ _).2 _ hi, Complex.ofReal_zero, zero_smul]
      · by_cases h : k' = N
        · subst h
          rw [(hΓ _).1, lp.single_apply_ne _ _ _ hk, map_zero, smul_zero]
        · exact (hΓ _).2 _ h

/-- Eigenvectors of `K_n` lie in `H¹`. -/
theorem EigenState.exists_isMomentum (hβ : 0 < βs) {W : Interaction d R} {m : Multipliers d L βs}
    {S : Set ℕ} {Γ : DensityMatrix d L} (E : EigenState (localK W m) S Γ) (i : E.Idx) :
    ∃ D, IsMomentum (E.vec i : L2 d L i.1) D := by
  have h := E.eig i
  rw [graph_localK hβ] at h
  obtain ⟨D, hD, -⟩ := h
  exact ⟨D, hD⟩

/-- The eigenvalue equation in form sense. -/
theorem EigenState.localForm_vec (hβ : 0 < βs) {W : Interaction d R} {m : Multipliers d L βs}
    {S : Set ℕ} {Γ : DensityMatrix d L} (E : EigenState (localK W m) S Γ) (i : E.Idx)
    {D : Fin i.1 → Fin d → L2 d L i.1} (hD : IsMomentum (E.vec i : L2 d L i.1) D)
    (φ : sector d L i.1) {Dφ : Fin i.1 → Fin d → L2 d L i.1}
    (hφ : IsMomentum (φ : L2 d L i.1) Dφ) :
    localForm W m (φ : L2 d L i.1) (E.vec i : L2 d L i.1) Dφ D = E.lam i * ⟪φ, E.vec i⟫_ℂ := by
  have h := E.eig i
  rw [graph_localK hβ] at h
  obtain ⟨D', hD', h⟩ := h
  rw [C.isMomentum_unique hD hD']
  rw [h φ Dφ hφ]
  exact inner_smul_right φ (E.vec i) (E.lam i : ℂ)

section State

variable {A : SectorOps d L} {S : Set ℕ} {Γ : DensityMatrix d L} (E : EigenState A S Γ)

theorem EigenState.p_nonneg (i : E.Idx) : 0 ≤ E.p i := by
  by_cases h : i.1 ∈ S
  · rw [E.p_of_mem i h]; exact div_nonneg (Real.exp_pos _).le E.Z_pos.le
  · rw [E.p_of_notMem i h]

theorem EigenState.norm_vec (i : E.Idx) : ‖E.vec i‖ = 1 := (E.b i.1).orthonormal.1 i.2

/-- `Tr(Γ X) = ∑ p_i ⟨b_i, X b_i⟩` for bounded `X`. -/
theorem EigenState.hasSum_trace (X : Fock d L →L[ℂ] Fock d L) :
    HasSum (fun i : E.Idx => (E.p i : ℂ) *
        ⟪(lp.single 2 i.1 (E.vec i) : Fock d L), X (lp.single 2 i.1 (E.vec i))⟫_ℂ)
      (ContinuousLinearMap.trace (Γ.op ∘L X)) := by
  obtain ⟨c, hc⟩ := exists_fockBasis_of E.b
  refine (ContinuousLinearMap.hasSum_inner_apply_trace c (I.op_comp_mem Γ X)).congr_fun fun i => ?_
  rw [hc, ContinuousLinearMap.comp_apply, ← Γ.pos.isSelfAdjoint.isSymmetric.apply_clm, E.op_single,
    inner_smul_left, Complex.conj_ofReal]

/-- Integrals of the momentum measure in the eigenbasis. -/
theorem EigenState.lintegral_eq {F : Space d → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (L ^ d) * ∫⁻ p, F p ∂Γ.momentumMeasure = ∑' i : E.Idx, ENNReal.ofReal (E.p i) *
      ∑' K, (∑ j, F (momentum L (K j))) * ENNReal.ofReal (‖coeff (E.vec i : L2 d L i.1) K‖ ^ 2) := by
  have hL : 0 < L ^ d := pow_pos Fact.out d
  have hN (k : Mode d) : ENNReal.ofReal (Γ.N k) = ∑' i : E.Idx, ENNReal.ofReal (E.p i) *
      ∑' K : Fin i.1 → Mode d, (((Finset.univ.filter fun j => K j = k).card : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (‖coeff (E.vec i : L2 d L i.1) K‖ ^ 2) := by
    have h1 := Complex.hasSum_re (E.hasSum_trace (occupation L k))
    have h0 (i : E.Idx) := hasSum_inner_occupation k (E.vec i)
    have h2 (i : E.Idx) : 0 ≤
        (⟪(lp.single 2 i.1 (E.vec i) : Fock d L), occupation L k (lp.single 2 i.1 (E.vec i))⟫_ℂ).re :=
      (h0 i).nonneg fun K => by positivity
    simp only [Complex.re_ofReal_mul] at h1
    rw [DensityMatrix.N, ← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun i => mul_nonneg (E.p_nonneg i) (h2 i)) h1.summable]
    refine tsum_congr fun i => ?_
    rw [ENNReal.ofReal_mul (E.p_nonneg i), ← (h0 i).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun K => by positivity) (h0 i).summable]
    congr 1
    refine tsum_congr fun K => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have h3 : ENNReal.ofReal (L ^ d) * ∫⁻ p, F p ∂Γ.momentumMeasure =
      ∑' k, ENNReal.ofReal (Γ.N k) * F (momentum L k) := by
    rw [DensityMatrix.momentumMeasure, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul hL.le, mul_inv_cancel₀ hL.ne', ENNReal.ofReal_one, one_mul]
    refine tsum_congr fun k => ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ hF, smul_eq_mul]
  rw [h3]
  simp_rw [hN, ← ENNReal.tsum_mul_right]
  rw [_root_.tsum_comm]
  refine tsum_congr fun i => ?_
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left]
  congr 1
  simp_rw [← ENNReal.tsum_mul_right]
  rw [_root_.tsum_comm]
  refine tsum_congr fun K => ?_
  rw [← tsum_card_mul (fun k => F (momentum L k)) K, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun k => by ring

theorem EigenState.density_eq :
    ENNReal.ofReal (L ^ d) * Γ.density = ∑' i : E.Idx, ENNReal.ofReal (E.p i * i.1) := by
  have h := E.lintegral_eq (F := fun _ => 1) measurable_const
  rw [lintegral_const, one_mul] at h
  rw [DensityMatrix.density, h]
  refine tsum_congr fun i => ?_
  have h1 := C.hasSum_norm_coeff_sq (E.vec i : L2 d L i.1)
  rw [show ‖(E.vec i : L2 d L i.1)‖ = 1 from E.norm_vec i, one_pow] at h1
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun K => by positivity) h1.summable,
    h1.tsum_eq, ENNReal.ofReal_mul (E.p_nonneg i)]
  simp

theorem EigenState.kineticDensity_eq
    (hD : ∀ i : E.Idx, ∃ D, IsMomentum (E.vec i : L2 d L i.1) D) :
    ENNReal.ofReal (L ^ d) * Γ.kineticDensity =
      ∑' i : E.Idx, ENNReal.ofReal (E.p i * kin (E.vec i : L2 d L i.1)) := by
  rw [DensityMatrix.kineticDensity, E.lintegral_eq (by fun_prop)]
  refine tsum_congr fun i => ?_
  obtain ⟨D, hD⟩ := hD i
  have h1 := (hasSum_kin hD).mul_left (1 / 2)
  rw [ENNReal.ofReal_mul (E.p_nonneg i), kin_eq hD, ← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun K => mul_nonneg (by norm_num) (mul_nonneg (C.sqMom_nonneg K) (by positivity))) h1.summable]
  congr 1
  refine tsum_congr fun K => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => by positivity), ← mul_assoc]
  congr 2
  rw [C.sqMom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  ring

end State

end NYMomentum.L

end
