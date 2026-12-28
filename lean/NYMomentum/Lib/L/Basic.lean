module

public import NYMomentum.Defs.DensityMatrix
public import NYMomentum.Defs.IsMomentum
public import NYMomentum.Defs.LocalK
public import NYMomentum.Defs.SectorOps
public import NYMomentum.Lib.C.Compact

/-!
# Gibbs states in an eigenbasis: definitions (tex 1946-2068)

The estimates of `c:gibbs` and `weak` are sums over a joint eigenbasis of `Γ` and of the exponent.
`EigenState A S Γ` records that `Γ` is the Gibbs state of `A` in the sectors `n ∈ S`: `S = univ` is the
grand-canonical and `S = {N}` the canonical ensemble.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.L

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R βs : ℝ}

/-- Kinetic energy `⟨ψ, T_n ψ⟩ = ½ ∑_K |K|² |ψ̂(K)|²`; meaningful for `ψ ∈ H¹`, see `kin_eq`. -/
def kin (ψ : L2 d L n) : ℝ := 1 / 2 * ∑' K, C.sqMom L K * ‖coeff ψ K‖ ^ 2

/-- The form inequality `c₁ T_n + q_n - C n ≤ K_n` on `H¹`, in every sector. In `weak` the functional `q`
is `c₂` times the expectation of the number of close pairs; `q = 0` is allowed. -/
def Coercive (W : Interaction d R) (m : Multipliers d L βs) (c₁ C : ℝ)
    (q : ∀ n, sector d L n → ℝ) : Prop :=
  ∀ (n : ℕ) (ψ : sector d L n) (D : Fin n → Fin d → L2 d L n), IsMomentum (ψ : L2 d L n) D →
    c₁ * kin (ψ : L2 d L n) + q n ψ - C * n * ‖ψ‖ ^ 2 ≤
      (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) D D).re

/-- `Γ = Z⁻¹ e^{-A}` on the sectors `n ∈ S` and `0` on the others, in an orthonormal eigenbasis. -/
structure EigenState (A : SectorOps d L) (S : Set ℕ) (Γ : DensityMatrix d L) where
  κ : ℕ → Type
  /-- eigenbasis of `A n` -/
  b : ∀ n, HilbertBasis (κ n) ℂ (sector d L n)
  /-- eigenvalues -/
  lam : (Σ n, κ n) → ℝ
  eig : ∀ i : Σ n, κ n, (b i.1 i.2, (lam i : ℂ) • b i.1 i.2) ∈ (A i.1).graph
  /-- partition function -/
  Z : ℝ
  Z_pos : 0 < Z
  /-- Gibbs weights -/
  p : (Σ n, κ n) → ℝ
  p_of_mem : ∀ i, i.1 ∈ S → p i = Real.exp (-lam i) / Z
  p_of_notMem : ∀ i, i.1 ∉ S → p i = 0
  hasSum_p : HasSum p 1
  op_single : ∀ i, Γ.op (lp.single 2 i.1 (b i.1 i.2)) = (p i : ℂ) • lp.single 2 i.1 (b i.1 i.2)

namespace EigenState

variable {A : SectorOps d L} {S : Set ℕ} {Γ : DensityMatrix d L}

/-- index set of the eigenbasis of Fock space -/
abbrev Idx (E : EigenState A S Γ) : Type := Σ n, E.κ n

/-- the eigenvector with index `i`, in the sector `i.1` -/
abbrev vec (E : EigenState A S Γ) (i : E.Idx) : sector d L i.1 := E.b i.1 i.2

end EigenState

/-- The constant of (e:ideal): `L^{-d} ∑_p e^{-s|p|²/2} ≤ idealC d s` for `L ≥ 1`. -/
def idealC (d : ℕ) (s : ℝ) : ℝ := (1 + 1 / (2 * √(Real.pi * (s / 2)))) ^ d

/-- The multipliers are bounded by `C₀` almost everywhere. -/
def BddBy (m : Multipliers d L βs) (C₀ : ℝ) : Prop :=
  ∀ᵐ x, |m.ζ x| ≤ C₀ ∧ ‖m.ξ x‖ ≤ C₀ ∧ |m.β x| ≤ C₀

end NYMomentum.L

end
