module

public import NYMomentum.Lib.I.PullThrough
public import NYMomentum.Lib.C.NegExp
public import NYMomentum.Lib.C.Peierls
public import NYMomentum.Defs.IsLocalGibbs
public import NYMomentum.Support.GraphLocalK
public import NYMomentum.Frozen.CompactResolventLocalK

/-!
# One-particle density matrix of the free local Gibbs state

If `K_1 f = λ f`, then `e^{-K_{n+1}} a(f)* = e^{-λ} a(f)* e^{-K_n}`, hence `Γ a(f)* = e^{-λ} a(f)* Γ`.
Cyclicity of the trace and the CAR give `γ f = (1 + e^λ)^{-1} f`. No basis of the `n`-particle
sectors made of Slater determinants is needed.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.I

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {βs : ℝ}

theorem exists_lower (hβ : 0 < βs) {R : ℝ} (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ c : ℝ, ∀ x : (localK W m n).domain, c * ‖(x : sector d L n)‖ ^ 2 ≤
      RCLike.re ⟪localK W m n x, (x : sector d L n)⟫_ℂ := by
  obtain ⟨C₀, h⟩ := C.exists_localK_lower hβ W m n
  refine ⟨-C₀, fun x => ?_⟩
  obtain ⟨S, hS, -, h2⟩ := h x
  refine le_trans ?_ h2
  have : 0 ≤ βs / 4 * S := by positivity
  linarith

/-- An eigenbasis of `K_n`. -/
theorem exists_eigenbasis (hβ : 0 < βs) {R : ℝ} (W : Interaction d R) (m : Multipliers d L βs)
    (n : ℕ) : ∃ (κ : Type) (b : HilbertBasis κ ℂ (sector d L n)) (lam : κ → ℝ),
      ∀ k, ∃ hk : b k ∈ (localK W m n).domain, localK W m n ⟨b k, hk⟩ = (lam k : ℂ) • b k :=
  (isSelfAdjoint_localK hβ W m n).exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent
    (compactResolvent_localK hβ W m n)

/-- Two bounded operators which agree on a Hilbert basis are equal. -/
theorem clm_ext_basis {H H' κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [NormedSpace ℂ H'] (b : HilbertBasis κ ℂ H)
    {S T : H →L[ℂ] H'} (h : ∀ k, S (b k) = T (b k)) : S = T := by
  refine ContinuousLinearMap.ext_on (s := Set.range b) ?_ ?_
  · have := b.dense_span
    rw [← Submodule.dense_iff_topologicalClosure_eq_top] at this
    exact this
  · rintro _ ⟨k, rfl⟩
    exact h k

/-- `e^{-K_{n+1}} a(f)* = e^{-λ} a(f)* e^{-K_n}`. -/
theorem negExp_creS (hβ : 0 < βs) (m : Multipliers d L βs) {f : sector d L 1} {lam : ℝ}
    (hf : (f, (lam : ℂ) • f) ∈ localGraph (freeInteraction d) m 1)
    {B : ∀ n, sector d L n →L[ℂ] sector d L n}
    (hB : ∀ n, IsNegExp _ (isSelfAdjoint_localK hβ (freeInteraction d) m n) (B n)) (n : ℕ) :
    B (n + 1) ∘L creS n (oneV (f : L2 d L 1)) =
      ((Real.exp (-lam) : ℝ) : ℂ) • (creS n (oneV (f : L2 d L 1)) ∘L B n) := by
  obtain ⟨κ, b, ν, hb⟩ := exists_eigenbasis hβ (freeInteraction d) m n
  obtain ⟨c, hc⟩ := exists_lower hβ (freeInteraction d) m n
  obtain ⟨c', hc'⟩ := exists_lower hβ (freeInteraction d) m (n + 1)
  refine clm_ext_basis b fun k => ?_
  obtain ⟨hk, hk'⟩ := hb k
  have h1 : (b k, (ν k : ℂ) • b k) ∈ localGraph (freeInteraction d) m n := by
    rw [← graph_localK hβ]
    exact (LinearPMap.mem_graph_iff _).2 ⟨⟨b k, hk⟩, rfl, hk'⟩
  have h2 := creS_mem_localGraph m hf h1
  rw [← graph_localK hβ] at h2
  obtain ⟨⟨x, hx⟩, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1 h2
  simp only at hx1 hx2
  subst hx1
  have h3 : localK (freeInteraction d) m (n + 1) ⟨creS n (oneV (f : L2 d L 1)) (b k), hx⟩ =
      ((ν k + lam : ℝ) : ℂ) • creS n (oneV (f : L2 d L 1)) (b k) := by
    rw [hx2, ← add_smul, map_smul, Complex.ofReal_add]
  have h4 := C.isNegExp_apply_eigenvector _ hc' (hB (n + 1)) hx h3
  have h5 := C.isNegExp_apply_eigenvector _ hc (hB n) hk hk'
  change B (n + 1) (creS n (oneV (f : L2 d L 1)) (b k)) =
    ((Real.exp (-lam) : ℝ) : ℂ) • creS n (oneV (f : L2 d L 1)) (B n (b k))
  rw [h4, h5, map_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3; ring

/-- `Γ a(f)* = e^{-λ} a(f)* Γ`. -/
theorem op_creation (hβ : 0 < βs) (m : Multipliers d L βs) {Γ : DensityMatrix d L}
    (hΓ : IsLocalGibbs hβ (freeInteraction d) m Γ) {f : sector d L 1} {lam : ℝ}
    (hf : (f, (lam : ℂ) • f) ∈ localGraph (freeInteraction d) m 1) :
    Γ.op ∘L (annihilation (oneV (f : L2 d L 1))).adjoint =
      ((Real.exp (-lam) : ℝ) : ℂ) • ((annihilation (oneV (f : L2 d L 1))).adjoint ∘L Γ.op) := by
  obtain ⟨B, hB, -, hop⟩ := hΓ
  refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => ?_)
  change Γ.op ((annihilation (oneV (f : L2 d L 1))).adjoint Ψ) n =
    ((Real.exp (-lam) : ℝ) : ℂ) • (annihilation (oneV (f : L2 d L 1))).adjoint (Γ.op Ψ) n
  rw [hop]
  cases n with
  | zero => rw [creation_zero, creation_zero, map_zero, smul_zero, smul_zero]
  | succ n =>
    have h := congrArg (fun T => T (Ψ n)) (negExp_creS hβ m hf hB n)
    change B (n + 1) (creS n (oneV (f : L2 d L 1)) (Ψ n)) =
      ((Real.exp (-lam) : ℝ) : ℂ) • creS n (oneV (f : L2 d L 1)) (B n (Ψ n)) at h
    rw [creation_succ, creation_succ, h, hop, map_smul, smul_comm]

/-- **The one-particle density matrix of the free gas** is `(1 + e^{K_1})^{-1}`. -/
theorem twoPt_eigenvector (hβ : 0 < βs) (m : Multipliers d L βs) {Γ : DensityMatrix d L}
    (hΓ : IsLocalGibbs hβ (freeInteraction d) m Γ) {f : sector d L 1} {lam : ℝ}
    (hf : (f, (lam : ℂ) • f) ∈ localGraph (freeInteraction d) m 1) (g : B.H1 d L) :
    twoPt Γ g (oneV (f : L2 d L 1)) =
      ((1 / (1 + Real.exp lam) : ℝ) : ℂ) * ⟪g, oneV (f : L2 d L 1)⟫_ℂ := by
  set F := oneV (f : L2 d L 1)
  have h1 := ev_comp_of_commute_scalar Γ (op_creation hβ m hΓ hf) (annihilation g)
  have h2 := congrArg (ev Γ) (car F g)
  rw [ev_add, ev_smul, ev_one, mul_one] at h2
  have h3 : twoPt Γ g F = ((Real.exp (-lam) : ℝ) : ℂ) * (⟪g, F⟫_ℂ - twoPt Γ g F) := by
    rw [← h2]; refine h1.trans ?_; rw [twoPt]; ring
  have he : ((Real.exp (-lam) : ℝ) : ℂ) * ((Real.exp lam : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have h0 : (1 + ((Real.exp lam : ℝ) : ℂ)) ≠ 0 := by
    have : (1 + Real.exp lam : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, one_div, inv_mul_eq_div,
    eq_div_iff h0]
  linear_combination ((Real.exp lam : ℝ) : ℂ) * h3 + (⟪g, F⟫_ℂ - twoPt Γ g F) * he

/-- `γ f = (1 + e^λ)^{-1} f` if `K_1 f = λ f`. -/
theorem oneParticle_eigenvector (hβ : 0 < βs) (m : Multipliers d L βs) {Γ : DensityMatrix d L}
    (hΓ : IsLocalGibbs hβ (freeInteraction d) m Γ) {γ : B.H1 d L →L[ℂ] B.H1 d L}
    (hγ : IsOneParticle Γ γ) {f : sector d L 1} {lam : ℝ}
    (hf : (f, (lam : ℂ) • f) ∈ localGraph (freeInteraction d) m 1) :
    γ (oneV (f : L2 d L 1)) = ((1 / (1 + Real.exp lam) : ℝ) : ℂ) • oneV (f : L2 d L 1) :=
  ext_inner_left ℂ fun g => (hγ _ g).trans
    ((twoPt_eigenvector hβ m hΓ hf g).trans (inner_smul_right _ _ _).symm)

end NYMomentum.I

end
