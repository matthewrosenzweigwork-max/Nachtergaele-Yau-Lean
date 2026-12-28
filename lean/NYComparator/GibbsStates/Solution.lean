module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum
public import NYMomentum.Frozen.CGibbsCanonical
public import NYMomentum.Frozen.CGibbsGrand
public import NYMomentum.Frozen.CIteratedLarge
public import NYMomentum.Frozen.CurrentError
public import NYMomentum.Frozen.CurrentOffdiagonal
public import NYMomentum.Frozen.CurrentSmeared
public import NYMomentum.Frozen.CurrentTested
public import NYMomentum.Frozen.CutoffLiminf
public import NYMomentum.Frozen.CutoffLower
public import NYMomentum.Frozen.CutoffWeight
public import NYMomentum.Frozen.CutoffWeightFixed
public import NYMomentum.Frozen.DecomposableNegative
public import NYMomentum.Frozen.DiscontinuousBeta
public import NYMomentum.Frozen.EConserved
public import NYMomentum.Frozen.EnergyDerivative
public import NYMomentum.Frozen.ExBox
public import NYMomentum.Frozen.ExBoxExists
public import NYMomentum.Frozen.ExBump
public import NYMomentum.Frozen.ExCos
public import NYMomentum.Frozen.ExCosOperator
public import NYMomentum.Frozen.FreeIndependent
public import NYMomentum.Frozen.GeneralData
public import NYMomentum.Frozen.HomogeneousFree
public import NYMomentum.Frozen.NoExponentialSubsequence
public import NYMomentum.Frozen.PFreeAnalytic
public import NYMomentum.Frozen.PFreeI
public import NYMomentum.Frozen.PFreeIntroweak
public import NYMomentum.Frozen.PFreeRigid
public import NYMomentum.Frozen.RInverse
public import NYMomentum.Frozen.RPoly
public import NYMomentum.Frozen.StableOfDecomposition
public import NYMomentum.Frozen.StablePeriodic
public import NYMomentum.Frozen.VariationTendstoZero
public import NYMomentum.Frozen.Weak
public import NYSupplement
public import NYSupplement.Frozen.CutoffBound
public import NYSupplement.Frozen.CutoffBoundEventually
public import NYSupplement.Frozen.CutoffBoundFails
public import NYSupplement.Frozen.CutoffBoundScaled
public import NYSupplement.Frozen.FtFtInv
public import NYSupplement.Frozen.NyCurrentError
public import NYSupplement.Frozen.NyCutoffWeight
public import NYSupplement.Frozen.NyCutoffWeightFixed
public import NYSupplement.Frozen.SeedDecay
public import NYSupplement.Frozen.SeedMomentIntegrable

/-!
Proofs of the statements in `Challenge`. The definitions and statements are repeated word for word.
Each structure is followed by its translation to the structure of the same name in the library, and
each theorem is proved by the theorem of the same name in the library (`NYMomentum`, `NYSupplement`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction Convolution

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace NYMomentumComparator

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ} (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]

/-- `B = e^{-A}` for the self-adjoint operator `A`: the spectral integral of `e^{-s}` is defined
everywhere and equals the bounded operator `B`. -/
def IsNegExp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (B : H →L[ℂ] H) : Prop :=
  (A.spectralPVM hA).spectralIntegral (fun s : ℝ => Complex.exp (-(s : ℂ))) (by fun_prop) =
    B.toLinearMap.toPMap ⊤

/-- A Fourier mode, `k ∈ ℤ^d`; its momentum is `2πk/L`. -/
abbrev Mode (d : ℕ) := Fin d → ℤ

/-- Euclidean space `ℝ^d`, for positions and momenta. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The torus `Λ_L = ℝ^d / (Lℤ)^d`, with Lebesgue measure of mass `L^d`. -/
abbrev Torus (d : ℕ) (L : ℝ) := Fin d → AddCircle L

/-- Positions `X = (x₁, …, xₙ)` of `n` particles on the torus. -/
abbrev Config (d : ℕ) (L : ℝ) (n : ℕ) := Fin n → Torus d L

/-- The divergence (5.4): for every `a > 0` and every sequence `M_j → ∞`, `∫_{|p| ≤ M_j} e^{a|p|}
dμ_j → ∞`. -/
def CutBlowUp (μ : ℕ → Measure (Space d)) : Prop :=
  ∀ a > 0, ∀ M : ℕ → ℝ, Tendsto M atTop atTop →
    Tendsto (fun j => ∫⁻ p in {p | ‖p‖ ≤ M j}, ENNReal.ofReal (Real.exp (a * ‖p‖)) ∂μ j) atTop (𝓝 ∞)

/-- The tail estimate (5.3): `e^{bM} ν(|p| > M) → ∞` for every `b > 0`. -/
def TailBlowUp (ν : Measure (Space d)) : Prop :=
  ∀ b > 0, Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * ν {p | M < ‖p‖}) atTop (𝓝 ∞)

/-- Every weak limit of a subsequence satisfies (5.3). -/
def LimitsBlowUp (μ : ℕ → Measure (Space d)) : Prop :=
  ∀ (φ : ℕ → ℕ) (ν : Measure (Space d)), StrictMono φ → IsFiniteMeasure ν →
    (∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂μ (φ j)) atTop (𝓝 (∫ p, f p ∂ν))) →
    TailBlowUp ν

/-- The hypotheses of Theorem 5.1: the measures are tight from some index on, and their masses are
bounded above and away from zero in the limit, see (5.2). -/
structure TightDense (μ : ℕ → Measure (Space d)) : Prop where
  tight : ∃ J, IsTightMeasureSet (μ '' Set.Ici J)
  lower : 0 < liminf (fun j => μ j Set.univ) atTop
  upper : limsup (fun j => μ j Set.univ) atTop < ∞

theorem TightDense.lib {μ : ℕ → Measure (Space d)} (h : TightDense μ) : NYMomentum.TightDense μ :=
  ⟨h.tight, h.lower, h.upper⟩

/-- A pair interaction: real, continuous, even, supported in the closed ball of radius `R`. That `W
≢ 0` and `L > 2R` is assumed separately, see `Standing`; `W = 0` is allowed here. -/
structure Interaction (d : ℕ) (R : ℝ) where
  toFun : Space d → ℝ
  continuous' : Continuous toFun
  even' : ∀ x, toFun (-x) = toFun x
  support' : tsupport toFun ⊆ Metric.closedBall 0 R

/-- The same interaction in the library. -/
def Interaction.lib (W : Interaction d R) : NYMomentum.Interaction d R :=
  ⟨W.toFun, W.continuous', W.even', W.support'⟩
/-- The converse of `Interaction.lib`. -/
def Interaction.ofLib (W : NYMomentum.Interaction d R) : Interaction d R :=
  ⟨W.toFun, W.continuous', W.even', W.support'⟩

/-- `L²(Λⁿ)` with complex values. -/
abbrev L2 (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) := Lp ℂ 2 (volume : Measure (Config d L n))

/-- The momentum `p = 2πk/L` of the mode `k`. -/
def momentum (L : ℝ) (k : Mode d) : Space d := WithLp.toLp 2 fun i => 2 * Real.pi / L * (k i : ℝ)

/-- The normalized plane wave `L^{-nd/2} ∏ⱼ exp(i pⱼ·xⱼ)` of `n` particles, `pⱼ = 2πKⱼ/L`. -/
def planeWave (L : ℝ) (K : Fin n → Mode d) (X : Config d L n) : ℂ :=
  ((L ^ (-(n * d : ℝ) / 2) : ℝ) : ℂ) * ∏ j, ∏ i, AddCircle.fourier (K j i) (X j i)

/-- The Fourier coefficient `ψ̂(P)`, the scalar product of `planeWave` with `ψ`. -/
def coeff (ψ : L2 d L n) (K : Fin n → Mode d) : ℂ := ∫ X, conj (planeWave L K X) * ψ X

/-- Used in `sector`: permuting the particles preserves Lebesgue measure. -/
theorem measurePreserving_perm (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun X : Config d L n => X ∘ σ) volume volume := by
  exact NYMomentum.measurePreserving_perm σ

/-- The `n`-particle space `⋀ⁿ L²(Λ)`: `ψ(x_{σ1}, …, x_{σn}) = sgn σ · ψ(x)` for every permutation
`σ`. -/
def sector (d : ℕ) (L : ℝ) [Fact (0 < L)] (n : ℕ) : Submodule ℂ (L2 d L n) :=
  ⨅ σ : Equiv.Perm (Fin n), LinearMap.ker
    ((Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_perm (d := d) (L := L) σ)).toContinuousLinearMap
      - ((Equiv.Perm.sign σ : ℤ) : ℂ) • ContinuousLinearMap.id ℂ (L2 d L n)).toLinearMap

/-- Fermionic Fock space, the Hilbert direct sum of the `n`-particle spaces. -/
abbrev Fock (d : ℕ) (L : ℝ) [Fact (0 < L)] := lp (fun n : ℕ => sector d L n) 2

/-- Used in `relOdd`: Fourier coefficients are additive. -/
theorem coeff_add (ψ φ : L2 d L n) (K : Fin n → Mode d) :
    coeff (ψ + φ) K = coeff ψ K + coeff φ K := by
  exact NYMomentum.A.coeff_add ψ φ K

/-- Used in `relOdd`: the zero function has coefficients zero. -/
theorem coeff_zero (K : Fin n → Mode d) : coeff (0 : L2 d L n) K = 0 := by
  exact NYMomentum.A.coeff_zero K

/-- Used in `relOdd`: Fourier coefficients are homogeneous. -/
theorem coeff_smul (c : ℂ) (ψ : L2 d L n) (K : Fin n → Mode d) :
    coeff (c • ψ) K = c * coeff ψ K := by
  exact NYMomentum.A.coeff_smul c ψ K

/-- Two-particle functions of total momentum zero, that is, the odd functions of `x₁ - x₂`. -/
def relOdd (L : ℝ) [Fact (0 < L)] : Submodule ℂ (sector 1 L 2) where
  carrier := {ψ | ∀ K : Fin 2 → Mode 1, K 0 + K 1 ≠ 0 → coeff (ψ : L2 1 L 2) K = 0}
  add_mem' := by
    intro ψ φ hψ hφ K hK
    rw [Submodule.coe_add, coeff_add, hψ K hK, hφ K hK, add_zero]
  zero_mem' := by
    intro K _
    rw [Submodule.coe_zero, coeff_zero]
  smul_mem' := by
    intro c ψ hψ K hK
    rw [Submodule.coe_smul, coeff_smul, hψ K hK, mul_zero]

/-- `‖ψ‖²_{a,n} = ∑_P (∑ⱼ e^{a|pⱼ|}) |ψ̂(P)|²` of (2.1), in `[0, ∞]`. -/
def expNormSq (a : ℝ) (ψ : L2 d L n) : ℝ≥0∞ :=
  ∑' K, ENNReal.ofReal ((∑ j, Real.exp (a * ‖momentum L (K j)‖)) * ‖coeff ψ K‖ ^ 2)

/-- `(-½Δ₁ - ½Δ₂ + v cos(2π(x₁ - x₂)/L)) ψ = Eψ`, in Fourier coefficients. -/
def IsCosEigen (v E : ℝ) (ψ : L2 1 L 2) : Prop :=
  ∀ K : Fin 2 → Mode 1, ((∑ j, ‖momentum L (K j)‖ ^ 2 / 2 : ℝ) : ℂ) * coeff ψ K +
    ∫ X, conj (planeWave L K X) *
      (((v : ℂ) * (AddCircle.fourier 1 (X 0 0 - X 1 0) : ℂ).re) * ψ X) = E * coeff ψ K

/-- A function on the unit torus as a periodic function on `ℝ^d`. -/
def lift1 {E : Type*} (f : Torus d 1 → E) (x : Fin d → ℝ) : E := f fun i => (x i : AddCircle (1 : ℝ))

/-- The decomposition (6.15): `W = W₀ + W₁`, `W₀ ≥ 0`, `W₀(0) > 0`, `W₁` positive definite. No
continuity of `W₀`, `W₁` is assumed, as in the source. -/
structure Decomposition (W : Interaction d R) where
  W₀ : Space d → ℝ
  W₁ : Space d → ℝ
  sum_eq : ∀ x, W.toFun x = W₀ x + W₁ x
  nonneg : ∀ x, 0 ≤ W₀ x
  pos_zero : 0 < W₀ 0
  posDef : ∀ (n : ℕ) (x : Fin n → Space d), (Matrix.of fun i j => W₁ (x i - x j)).PosSemidef

/-- The same decomposition in the library. -/
def Decomposition.lib {W : Interaction d R} (D : Decomposition W) :
    NYMomentum.Decomposition W.lib :=
  ⟨D.W₀, D.W₁, D.sum_eq, D.nonneg, D.pos_zero, D.posDef⟩
/-- The converse of `Decomposition.lib`. -/
def Decomposition.ofLib {W : NYMomentum.Interaction d R} (D : NYMomentum.Decomposition W) :
    Decomposition (Interaction.ofLib W) :=
  ⟨D.W₀, D.W₁, D.sum_eq, D.nonneg, D.pos_zero, D.posDef⟩

/-- `Dψ j i` is `P_{j,i} ψ`, `P = -i∇`, in Fourier coefficients; so `ψ ∈ H¹`. -/
def IsMomentum (ψ : L2 d L n) (Dψ : Fin n → Fin d → L2 d L n) : Prop :=
  ∀ j i K, coeff (Dψ j i) K = ((momentum L (K j)).ofLp i : ℂ) * coeff ψ K

/-- Multipliers of a local Gibbs state (l. 829-830): measurable, essentially bounded, with `β ≥ β_*`
almost everywhere. -/
structure Multipliers (d : ℕ) (L : ℝ) [Fact (0 < L)] (βs : ℝ) where
  ζ : Torus d L → ℝ
  ξ : Torus d L → Space d
  β : Torus d L → ℝ
  meas : Measurable ζ ∧ Measurable ξ ∧ Measurable β
  bdd : ∃ C, ∀ᵐ x, |ζ x| ≤ C ∧ ‖ξ x‖ ≤ C ∧ |β x| ≤ C
  lower : ∀ᵐ x, βs ≤ β x

/-- The same multipliers in the library. -/
def Multipliers.lib {βs : ℝ} (m : Multipliers d L βs) : NYMomentum.Multipliers d L βs :=
  ⟨m.ζ, m.ξ, m.β, m.meas, m.bdd, m.lower⟩
/-- The converse of `Multipliers.lib`. -/
def Multipliers.ofLib {βs : ℝ} (m : NYMomentum.Multipliers d L βs) : Multipliers d L βs :=
  ⟨m.ζ, m.ξ, m.β, m.meas, m.bdd, m.lower⟩

/-- A family of (unbounded) operators, one on each `n`-particle space. -/
abbrev SectorOps (d : ℕ) (L : ℝ) [Fact (0 < L)] := ∀ n, sector d L n →ₗ.[ℂ] sector d L n

/-- The graph of the direct sum of operators `A_n` on the `n`-particle spaces. -/
def fockGraph (A : ∀ n, sector d L n →ₗ.[ℂ] sector d L n) : Submodule ℂ (Fock d L × Fock d L) where
  carrier := {u | ∀ n, (u.1 n, u.2 n) ∈ (A n).graph}
  add_mem' ha hb n := (A n).graph.add_mem (ha n) (hb n)
  zero_mem' n := (A n).graph.zero_mem
  smul_mem' c _ hu n := (A n).graph.smul_mem c (hu n)

/-- `A = a(f)`: `(a(f)Ψ)ₙ(X) = √(n+1) ∫ conj f(x) Ψₙ₊₁(x, X) dx` for every `n`. -/
def IsAnnihilation (f : Lp ℂ 2 (volume : Measure (Torus d L))) (A : Fock d L →L[ℂ] Fock d L) : Prop :=
  ∀ (Ψ : Fock d L) (n : ℕ), ∀ᵐ X : Config d L n,
    ((A Ψ n : L2 d L n) : Config d L n → ℂ) X =
      (Real.sqrt (n + 1) : ℂ) * ∫ x, conj (f x) * ((Ψ (n + 1) : L2 d L (n + 1)) : _ → ℂ) (Fin.cons x X)

/-- The normalized plane wave `e_p(x) = L^{-d/2} e^{ip·x}` of one particle. -/
def planeWave1 (L : ℝ) [Fact (0 < L)] (k : Mode d) (x : Torus d L) : ℂ :=
  ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ∏ i, AddCircle.fourier (k i) (x i)

/-- The representative of a point of the torus in the centred cube `[-L/2, L/2)^d`. -/
def rep (x : Torus d L) : Space d :=
  WithLp.toLp 2 fun i => ((AddCircle.equivIco L (-(L / 2)) (x i) : ℝ))

/-- The periodization `W_L(x) = ∑_{k ∈ ℤ^d} W(x + Lk)`; it equals `W` on the centred cube if `L >
2R`, see `periodic_eq`. -/
def Interaction.periodic (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (x : Torus d L) : ℝ :=
  ∑' k : Mode d, W.toFun (rep x + WithLp.toLp 2 fun i => L * (k i : ℝ))

/-- The interaction energy `V_n(X) = ∑_{i<j} W_L(xᵢ - xⱼ)`, see (1.6). -/
def pairPotential (W : Interaction d R) (X : Config d L n) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, W.periodic L (X i - X j)

/-- Used in `annihilation`: exactly one bounded operator satisfies `IsAnnihilation f`. -/
theorem existsUnique_annihilation (f : Lp ℂ 2 (volume : Measure (Torus d L))) :
    ∃! A : Fock d L →L[ℂ] Fock d L, IsAnnihilation f A := by
  exact NYMomentum.existsUnique_annihilation f

/-- The annihilation operator `a(f)`, the unique operator with `IsAnnihilation f`. -/
def annihilation (f : Lp ℂ 2 (volume : Measure (Torus d L))) : Fock d L →L[ℂ] Fock d L :=
  (existsUnique_annihilation f).choose

/-- Used in `occupation`: plane waves are square integrable. -/
theorem memLp_planeWave1 (k : Mode d) :
    MemLp (planeWave1 L k) 2 (volume : Measure (Torus d L)) := by
  exact NYMomentum.memLp_planeWave1 k

/-- `φ = (m(P) + s·V_n) ψ`, the symbol `m(P)` acting on Fourier coefficients. -/
def EnergyRel (W : Interaction d R) (m : (Fin n → Mode d) → ℝ) (s : ℝ) (ψ φ : L2 d L n) : Prop :=
  ∀ K, coeff φ K = (m K : ℂ) * coeff ψ K
      + ∫ X, conj (planeWave L K X) * ((s * pairPotential W X : ℝ) : ℂ) * ψ X

/-- Used in `energyGraph`: the relation is additive. -/
theorem EnergyRel.add {W : Interaction d R} {m : (Fin n → Mode d) → ℝ} {s : ℝ}
    {ψ φ ψ' φ' : L2 d L n} (h : EnergyRel W m s ψ φ) (h' : EnergyRel W m s ψ' φ') :
    EnergyRel W m s (ψ + ψ') (φ + φ') := by
  exact NYMomentum.A.EnergyRel.add (W := W.lib) h h'

/-- Used in `energyGraph`: the relation contains `(0, 0)`. -/
theorem EnergyRel.zero (W : Interaction d R) (m : (Fin n → Mode d) → ℝ) (s : ℝ) :
    EnergyRel W m s (0 : L2 d L n) 0 := by
  exact NYMomentum.A.EnergyRel.zero W.lib m s

/-- Used in `energyGraph`: the relation is homogeneous. -/
theorem EnergyRel.smul {W : Interaction d R} {m : (Fin n → Mode d) → ℝ} {s : ℝ}
    {ψ φ : L2 d L n} (c : ℂ) (h : EnergyRel W m s ψ φ) :
    EnergyRel W m s (c • ψ) (c • φ) := by
  exact NYMomentum.A.EnergyRel.smul (W := W.lib) c h

/-- The graph of `m(P) + s·V_n` on antisymmetric functions, `m(P)` acting on Fourier coefficients.
The domain consists of all `ψ` for which the result is in `L²`. -/
def energyGraph (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (n : ℕ)
    (m : (Fin n → Mode d) → ℝ) (s : ℝ) : Submodule ℂ (sector d L n × sector d L n) where
  carrier := {u | ∀ K, coeff (u.2 : L2 d L n) K = (m K : ℂ) * coeff (u.1 : L2 d L n) K
      + ∫ X, conj (planeWave L K X) * ((s * pairPotential W X : ℝ) : ℂ) * (u.1 : L2 d L n) X}
  add_mem' := by exact fun ha hb => EnergyRel.add ha hb
  zero_mem' := by exact EnergyRel.zero W m s
  smul_mem' := by exact fun c _ h => EnergyRel.smul c h

/-- The Hamiltonian (1.6), `H_n = -½ ∑ⱼ Δⱼ + V_n`, on the `n`-particle space. -/
def hamiltonianN (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    sector d L n →ₗ.[ℂ] sector d L n :=
  (energyGraph W L n (fun K => ∑ j, ‖momentum L (K j)‖ ^ 2 / 2) 1).toLinearPMap

/-- The Hamiltonian `H = ⨁ H_n` on Fock space. -/
def hamiltonian (W : Interaction d R) (L : ℝ) [Fact (0 < L)] : Fock d L →ₗ.[ℂ] Fock d L :=
  (fockGraph (hamiltonianN W L)).toLinearPMap

/-- The free gas, `W = 0`. -/
def freeInteraction (d : ℕ) : Interaction d 0 where
  toFun _ := 0
  continuous' := continuous_const
  even' _ := rfl
  support' := by simp [tsupport]

/-- `β(H - α·P_tot - μ𝒩)` on each `n`-particle space. -/
def homK (W : Interaction d R) (L : ℝ) [Fact (0 < L)] (β μ : ℝ) (α : Space d) : SectorOps d L :=
  fun n => (energyGraph W L n
    (fun K => β * (∑ j, (‖momentum L (K j)‖ ^ 2 / 2 - ⟪α, momentum L (K j)⟫_ℝ) - μ * n)) β).toLinearPMap

/-- Stability (6.1): `∑_{i<j} W(xᵢ - xⱼ) ≥ -Bn` for some `B ≥ 0` and all `n ≥ 2`. -/
def Interaction.Stable (W : Interaction d R) : Prop :=
  ∃ B ≥ 0, ∀ n ≥ 2, ∀ x : Fin n → Space d,
    -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)

/-- The divergence (6.41) for both weights `w(r) = e^{cr}` and `w(r) = e^{cr²}`, every `c > 0`:
first `liminf` in the volume, then `K → ∞`. -/
def IteratedBlowUp (μ : ℕ → Measure (Space d)) : Prop :=
  ∀ c > 0, ∀ w ∈ ({fun r => Real.exp (c * r), fun r => Real.exp (c * r ^ 2)} : Set (ℝ → ℝ)),
    Tendsto (fun K : ℝ => liminf (fun j => ∫⁻ p in {p | ‖p‖ ≤ K}, ENNReal.ofReal (w ‖p‖) ∂μ j) atTop)
      atTop (𝓝 ∞)

/-- The variation (6.16) of `√β` over the range of the interaction, an essential supremum; `‖rep (x
- y)‖` is the distance on the torus. -/
def Multipliers.variation {βs L : ℝ} [Fact (0 < L)] (m : Multipliers d L βs) (R : ℝ) : ℝ≥0∞ :=
  essSup (fun z : Torus d L × Torus d L =>
    if ‖rep (z.1 - z.2)‖ ≤ R then ENNReal.ofReal |√(m.β z.1) - √(m.β z.2)| else 0) volume

/-- The symbol `k(X, p) = ½β₀(X)|p|² - ξ₀(X)·p - ζ₀(X)` of Proposition 7.1. -/
def symbolK {βs : ℝ} (m : Multipliers d 1 βs) (X : Torus d 1) (p : Space d) : ℝ :=
  m.β X / 2 * ‖p‖ ^ 2 - ⟪m.ξ X, p⟫_ℝ - m.ζ X

/-- The derivative `∂ᵢ a_x` of the field, with the modes in `S` and weights `w`. -/
def gradField (L : ℝ) [Fact (0 < L)] (S : Finset (Mode d)) (w : Mode d → ℂ) (i : Fin d)
    (x : Torus d L) : Fock d L →L[ℂ] Fock d L :=
  ∑ k ∈ S, (w k * (Complex.I * (momentum L k).ofLp i) * planeWave1 L k x) •
    annihilation (memLp_planeWave1 (L := L) k).toLp

/-- The Laplacian `Δa_x` of the field, with the modes in `S` and weights `w`. -/
def lapField (L : ℝ) [Fact (0 < L)] (S : Finset (Mode d)) (w : Mode d → ℂ)
    (x : Torus d L) : Fock d L →L[ℂ] Fock d L :=
  ∑ k ∈ S, (w k * (-(‖momentum L k‖ ^ 2 : ℝ) : ℂ) * planeWave1 L k x) •
    annihilation (memLp_planeWave1 (L := L) k).toLp

/-- The form of `K_n`: (3.5) summed over the particles, plus `∑_{i<j} ½(β(xᵢ) + β(xⱼ)) W_L(xᵢ -
xⱼ)`. -/
def localForm {βs : ℝ} (W : Interaction d R) (m : Multipliers d L βs)
    (f g : L2 d L n) (Df Dg : Fin n → Fin d → L2 d L n) : ℂ :=
  ∫ X : Config d L n,
    ((1 / 2 : ℂ) * ∑ j, ∑ i, (m.β (X j) : ℂ) * (conj (Df j i X) * Dg j i X)
      - (1 / 2 : ℂ) * ∑ j, ∑ i, ((m.ξ (X j)).ofLp i : ℂ) *
          (conj (f X) * Dg j i X + conj (Df j i X) * g X)
      - ∑ j, (m.ζ (X j) : ℂ) * (conj (f X) * g X)
      + ∑ i, ∑ j ∈ Finset.Ioi i,
          (((m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) : ℝ) : ℂ) * (conj (f X) * g X))

/-- Used in `localGraph`: the zero function has momentum zero. -/
theorem isMomentum_zero : IsMomentum (0 : L2 d L n) 0 := by
  exact NYMomentum.C.isMomentum_zero

/-- Used in `localGraph`: the momentum of a sum is the sum of the momenta. -/
theorem isMomentum_add {f g : L2 d L n} {Df Dg : Fin n → Fin d → L2 d L n}
    (hf : IsMomentum f Df) (hg : IsMomentum g Dg) : IsMomentum (f + g) (Df + Dg) := by
  exact NYMomentum.C.isMomentum_add hf hg

/-- Used in `localGraph`: the momentum of a multiple is the multiple of the momentum. -/
theorem isMomentum_smul (c : ℂ) {f : L2 d L n} {Df : Fin n → Fin d → L2 d L n}
    (hf : IsMomentum f Df) : IsMomentum (c • f) (c • Df) := by
  exact NYMomentum.C.isMomentum_smul c hf

/-- Used in `localGraph`: the form is additive in its second argument. -/
theorem localForm_add_right {βs : ℝ} (W : Interaction d R) (m : Multipliers d L βs) (f g g' : L2 d L n)
    (Df Dg Dg' : Fin n → Fin d → L2 d L n) :
    localForm W m f (g + g') Df (Dg + Dg') =
      localForm W m f g Df Dg + localForm W m f g' Df Dg' := by
  exact NYMomentum.C.localForm_add_right W.lib m.lib f g g' Df Dg Dg'

/-- Used in `localGraph`: the form is homogeneous in its second argument. -/
theorem localForm_smul_right {βs : ℝ} (W : Interaction d R) (m : Multipliers d L βs) (c : ℂ)
    (f g : L2 d L n) (Df Dg : Fin n → Fin d → L2 d L n) :
    localForm W m f (c • g) Df (c • Dg) = c * localForm W m f g Df Dg := by
  exact NYMomentum.C.localForm_smul_right W.lib m.lib c f g Df Dg

/-- The graph of the operator of the form: `ψ` has a momentum, and the form of `(φ, ψ)` equals `⟪φ,
g⟫` for all antisymmetric `φ` in `H¹`. -/
def localGraph {βs : ℝ} (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    Submodule ℂ (sector d L n × sector d L n) where
  carrier := {u | ∃ Dψ, IsMomentum (u.1 : L2 d L n) Dψ ∧
    ∀ (φ : sector d L n) (Dφ), IsMomentum (φ : L2 d L n) Dφ →
      localForm W m (φ : L2 d L n) (u.1 : L2 d L n) Dφ Dψ = ⟪φ, u.2⟫_ℂ}
  add_mem' := by
    rintro u v ⟨Du, hu, h⟩ ⟨Dv, hv, h'⟩
    refine ⟨Du + Dv, isMomentum_add hu hv, fun φ Dφ hφ => ?_⟩
    exact (localForm_add_right W m _ _ _ _ _ _).trans
      (by rw [h φ Dφ hφ, h' φ Dφ hφ, Prod.snd_add, inner_add_right])
  zero_mem' := by
    refine ⟨0, isMomentum_zero, fun φ Dφ _ => ?_⟩
    have h := localForm_smul_right W m 0 (φ : L2 d L n) 0 Dφ 0
    rw [zero_smul, zero_smul, zero_mul] at h
    exact h.trans (inner_zero_right _).symm
  smul_mem' := by
    rintro c u ⟨Du, hu, h⟩
    refine ⟨c • Du, isMomentum_smul c hu, fun φ Dφ hφ => ?_⟩
    exact (localForm_smul_right W m c _ _ _ _).trans
      (by rw [h φ Dφ hφ, Prod.smul_snd, inner_smul_right])

/-- The generator `K_n` of (3.1), the operator of `localForm`, on each `n`-particle space. -/
def localK {βs : ℝ} (W : Interaction d R) (m : Multipliers d L βs) : SectorOps d L :=
  fun n => (localGraph W m n).toLinearPMap

/-- The map `x ↦ x/L` from the torus of side `L` to the unit torus. -/
def scaleMap (d : ℕ) (L : ℝ) [Fact (0 < L)] (x : Torus d L) : Torus d 1 :=
  fun i => (((rep x).ofLp i / L : ℝ) : AddCircle (1 : ℝ))

/-- Used in `Multipliers.scale`: the map `x ↦ x/L` is continuous. -/
theorem continuous_scaleMap : Continuous (scaleMap d L) := by
  exact NYMomentum.C.continuous_scaleMap

/-- Used in `Multipliers.scale`: preimages of null sets are null. -/
theorem quasiMeasurePreserving_scaleMap :
    QuasiMeasurePreserving (scaleMap d L) volume volume := by
  exact NYMomentum.C.quasiMeasurePreserving_scaleMap

/-- The multipliers (6.14), `(ζ, ξ, β)(x) = (ζ₀, ξ₀, β₀)(x/L)`. -/
def Multipliers.scale {βs : ℝ} (m : Multipliers d 1 βs) (L : ℝ) [Fact (0 < L)] :
    Multipliers d L βs where
  ζ x := m.ζ fun i => ((rep x).ofLp i / L : ℝ)
  ξ x := m.ξ fun i => ((rep x).ofLp i / L : ℝ)
  β x := m.β fun i => ((rep x).ofLp i / L : ℝ)
  meas := by exact ⟨m.meas.1.comp continuous_scaleMap.measurable,
    m.meas.2.1.comp continuous_scaleMap.measurable, m.meas.2.2.comp continuous_scaleMap.measurable⟩
  bdd := by exact m.bdd.imp fun _ h => quasiMeasurePreserving_scaleMap.ae h
  lower := by exact quasiMeasurePreserving_scaleMap.ae m.lower

/-- Used in `Fock`-space constructions: the `n`-particle space is closed, hence complete. -/
theorem isClosed_sector : IsClosed (sector d L n : Set (L2 d L n)) := by
  exact NYMomentum.isClosed_sector

instance : CompleteSpace (sector d L n) := isClosed_sector.completeSpace_coe

/-- A state on Fock space: a bounded operator `Γ ≥ 0` with trace one. -/
structure DensityMatrix (d : ℕ) (L : ℝ) [Fact (0 < L)] where
  op : Fock d L →L[ℂ] Fock d L
  pos : op.IsPositive
  trace_one : op.positiveTrace = 1

/-- The same state in the library. -/
def DensityMatrix.lib (Γ : DensityMatrix d L) : NYMomentum.DensityMatrix d L :=
  ⟨Γ.op, Γ.pos, Γ.trace_one⟩
/-- The converse of `DensityMatrix.lib`. -/
def DensityMatrix.ofLib (Γ : NYMomentum.DensityMatrix d L) : DensityMatrix d L :=
  ⟨Γ.op, Γ.pos, Γ.trace_one⟩

/-- The occupation number operator `n_p = a_p^* a_p`, with `a_p = a(e_p)`. -/
def occupation (L : ℝ) [Fact (0 < L)] (k : Mode d) : Fock d L →L[ℂ] Fock d L :=
  (annihilation (memLp_planeWave1 (L := L) k).toLp).adjoint ∘L annihilation (memLp_planeWave1 k).toLp

/-- The mean occupation `N_p(Γ) = Tr(Γ n_p)`, see (1.7). -/
def DensityMatrix.N (Γ : DensityMatrix d L) (k : Mode d) : ℝ :=
  (ContinuousLinearMap.trace (Γ.op ∘L occupation L k)).re

/-- The exponential moment `M_a(Γ) = L^{-d} ∑_p e^{a|p|} N_p(Γ)` of (1.7), in `[0, ∞]`. -/
def DensityMatrix.M (Γ : DensityMatrix d L) (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((L ^ d)⁻¹) *
    ∑' k : Mode d, ENNReal.ofReal (Real.exp (a * ‖momentum L k‖) * Γ.N k)

/-- The momentum tail `R(M) = L^{-d} ∑_{|p| > M} N_p(Γ)`, in `[0, ∞]`. -/
def DensityMatrix.tail (Γ : DensityMatrix d L) (M : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((L ^ d)⁻¹) *
    ∑' k : {k : Mode d // M < ‖momentum L k‖}, ENNReal.ofReal (Γ.N k)

/-- Used in `propagator` (l. 205-213): `H` is self-adjoint. -/
theorem isSelfAdjoint_hamiltonian (W : Interaction d R) :
    IsSelfAdjoint (hamiltonian W L) := by
  exact NYMomentum.isSelfAdjoint_hamiltonian W.lib

/-- The unitary group `e^{-itH}`, by the spectral theorem. -/
def propagator (W : Interaction d R) (t : ℝ) : Fock d L →L[ℂ] Fock d L :=
  ((hamiltonian W L).spectralPVM (isSelfAdjoint_hamiltonian W)).integral
    (TauCeti.BoundedBorelFunction.expSymbol (-t))

/-- Used in `DensityMatrix.evolve`: `e^{-itH} Γ e^{itH}` is a state. -/
theorem evolve_aux (W : Interaction d R) (Γ : DensityMatrix d L) (t : ℝ) :
    ((propagator W t) ∘L Γ.op ∘L (propagator W (-t))).IsPositive ∧
    ((propagator W t) ∘L Γ.op ∘L (propagator W (-t))).positiveTrace = 1 := by
  exact NYMomentum.evolve_aux W.lib Γ.lib t

/-- The evolved state `Γ(t) = e^{-itH} Γ e^{itH}` (l. 213-214). -/
def DensityMatrix.evolve (Γ : DensityMatrix d L) (W : Interaction d R) (t : ℝ) :
    DensityMatrix d L :=
  ⟨(propagator W t) ∘L Γ.op ∘L (propagator W (-t)), (evolve_aux W Γ t).1, (evolve_aux W Γ t).2⟩

/-- The time-averaged momentum measure (5.1) per unit volume, over the interval `[t₀, t₀ + τ]`. -/
def DensityMatrix.averagedMeasure (Γ : DensityMatrix d L) (W : Interaction d R) (t₀ τ : ℝ) :
    Measure (Space d) :=
  ENNReal.ofReal ((τ * L ^ d)⁻¹) • Measure.sum fun k : Mode d =>
    (∫⁻ t in Set.Icc t₀ (t₀ + τ), ENNReal.ofReal ((Γ.evolve W t).N k)) •
      Measure.dirac (momentum L k)

/-- The momentum measure per unit volume, `L^{-d} ∑_p N_p(Γ) δ_p`. -/
def DensityMatrix.momentumMeasure (Γ : DensityMatrix d L) : Measure (Space d) :=
  ENNReal.ofReal ((L ^ d)⁻¹) •
    Measure.sum fun k : Mode d => ENNReal.ofReal (Γ.N k) • Measure.dirac (momentum L k)

/-- The mean particle number per unit volume, in `[0, ∞]`. -/
def DensityMatrix.density (Γ : DensityMatrix d L) : ℝ≥0∞ := Γ.momentumMeasure Set.univ

/-- The mean kinetic energy per unit volume, `∫ ½|p|²` against the momentum measure. -/
def DensityMatrix.kineticDensity (Γ : DensityMatrix d L) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (‖p‖ ^ 2 / 2) ∂Γ.momentumMeasure

/-- The Gaussian moment `L^{-d} ∑_p e^{c|p|²} N_p(Γ)` of (1.8), in `[0, ∞]`. -/
def DensityMatrix.gaussian (Γ : DensityMatrix d L) (c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((L ^ d)⁻¹) *
    ∑' k : Mode d, ENNReal.ofReal (Real.exp (c * ‖momentum L k‖ ^ 2) * Γ.N k)

/-- `Γ = e^{-A_N} / Tr e^{-A_N}`, a canonical state with `N` particles; the trace is finite. -/
def IsCanonical (A : SectorOps d L) (hA : ∀ n, IsSelfAdjoint (A n)) (N : ℕ)
    (Γ : DensityMatrix d L) : Prop :=
  ∃ B : sector d L N →L[ℂ] sector d L N, IsNegExp (A N) (hA N) B ∧ B.positiveTrace ≠ ∞ ∧
    ∀ Ψ : Fock d L, Γ.op Ψ N = ((B.positiveTrace.toReal⁻¹ : ℝ) : ℂ) • B (Ψ N) ∧
      ∀ n ≠ N, Γ.op Ψ n = 0

/-- `Γ = ⨁ e^{-A_n} / ∑_n Tr e^{-A_n}`, a grand-canonical state; the partition function is finite.
-/
def IsGrandCanonical (A : SectorOps d L) (hA : ∀ n, IsSelfAdjoint (A n)) (Γ : DensityMatrix d L) :
    Prop :=
  ∃ B : ∀ n, sector d L n →L[ℂ] sector d L n, (∀ n, IsNegExp (A n) (hA n) (B n)) ∧
    ∑' n, (B n).positiveTrace ≠ ∞ ∧
    ∀ (Ψ : Fock d L) (n : ℕ),
      Γ.op Ψ n = (((∑' n, (B n).positiveTrace).toReal⁻¹ : ℝ) : ℂ) • B n (Ψ n)

/-- Used in `IsLocalGibbs` (l. 886-892): `K_n` is self-adjoint if `β ≥ β_* > 0`. -/
theorem isSelfAdjoint_localK {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) (n : ℕ) : IsSelfAdjoint (localK W m n) := by
  exact NYMomentum.isSelfAdjoint_localK hβ W.lib m.lib n

/-- The grand-canonical local Gibbs state (3.2) with multipliers `m`; its partition function is
finite. -/
abbrev IsLocalGibbs {βs L : ℝ} [Fact (0 < L)] (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) (Γ : DensityMatrix d L) : Prop :=
  IsGrandCanonical (localK W m) (isSelfAdjoint_localK hβ W m) Γ

/-- Used in `DensityMatrix.expect`: a direct sum of self-adjoint operators is self-adjoint. -/
theorem isSelfAdjoint_fockGraph {L : ℝ} [Fact (0 < L)] (A : SectorOps d L)
    (hA : ∀ n, IsSelfAdjoint (A n)) : IsSelfAdjoint (fockGraph A).toLinearPMap := by
  exact NYMomentum.isSelfAdjoint_fockGraph A hA

/-- `Tr(ΓA) = sup_m Tr(Γ A 1_{|A| ≤ m})` in `[0, ∞]`, for `A = ⨁ A_n ≥ 0`. It is used only for `A =
H + B𝒩 ≥ 0`. -/
def DensityMatrix.expect {L : ℝ} [Fact (0 < L)] (Γ : DensityMatrix d L) (A : SectorOps d L)
    (hA : ∀ n, IsSelfAdjoint (A n)) : ℝ≥0∞ :=
  ⨆ m : ℕ, ENNReal.ofReal (ContinuousLinearMap.trace (Γ.op ∘L
    (((fockGraph A).toLinearPMap.spectralPVM (isSelfAdjoint_fockGraph A hA)).integral
      (TauCeti.BoundedBorelFunction.truncate (fun s : ℝ => (s : ℂ)) (by fun_prop) m)))).re

/-- Used in the homogeneous Gibbs states (l. 1950): `β(H_n - α·P_tot - μn)` is self-adjoint. -/
theorem isSelfAdjoint_homK (W : Interaction d R) (L : ℝ) [Fact (0 < L)] {β : ℝ} (hβ : 0 < β)
    (μ : ℝ) (α : Space d) (n : ℕ) : IsSelfAdjoint (homK W L β μ α n) := by
  exact NYMomentum.isSelfAdjoint_homK W.lib L hβ μ α n

/-- `Z = Tr exp(λ⁰𝒩 + λ⃗·P_tot - λ⁴H)` with `λ⁴ > 0`, finite and positive (l. 2440). -/
def IsPartition (W : Interaction 3 R) (L : ℝ) [Fact (0 < L)] (l0 : ℝ) (l : Space 3) {l4 : ℝ}
    (h4 : 0 < l4) (Z : ℝ) : Prop :=
  ∃ B : ∀ n, sector 3 L n →L[ℂ] sector 3 L n,
    (∀ n, IsNegExp _ (isSelfAdjoint_homK W L h4 (l0 / l4) (l4⁻¹ • l) n) (B n)) ∧
    ∑' n, (B n).positiveTrace = ENNReal.ofReal Z ∧ 0 < Z

/-- The kinetic part `-(i/4)(∇a^* Δa - Δa^* ∇a)(x)` of the energy current, `i`-th component, over
the modes in `S`. -/
def kineticCurrent (L : ℝ) [Fact (0 < L)] (S : Finset (Mode d)) (w : Mode d → ℂ) (i : Fin d)
    (x : Torus d L) : Fock d L →L[ℂ] Fock d L :=
  (-Complex.I / 4) • ((gradField L S w i x).adjoint ∘L lapField L S w x -
    (lapField L S w x).adjoint ∘L gradField L S w i x)

/-- `g_λ(x) = λ^{-d/2} g(x/λ)`; Nachtergaele and Yau have `d = 3`. -/
def dilate (g : Space d → ℂ) (lam : ℝ) (x : Space d) : ℂ :=
  ((lam ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * g (lam⁻¹ • x)

/-- `f̂(p) = ∫ e^{-ip·x} f(x) dx`. The source states no convention; for given `ĥ_M`, `φ̂_M` does not
depend on the constant in front of the integral. -/
def ft (f : Space d → ℂ) (p : Space d) : ℂ :=
  ∫ x, Complex.exp (-(Complex.I * ((⟪p, x⟫_ℝ : ℝ) : ℂ))) * f x

/-- The inverse of `ft`: `(2π)^{-d} ∫ e^{ip·x} F(p) dp`. -/
def ftInv (F : Space d → ℂ) (x : Space d) : ℂ :=
  (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * ∫ p, Complex.exp (Complex.I * ((⟪p, x⟫_ℝ : ℝ) : ℂ)) * F p

/-- `H = ĥ_M`: equal to 1 for `|p| ≤ M` and to 0 for `|p| ≥ 2M`. The source calls `h_M` smooth,
which is automatic; smoothness of `ĥ_M` is an assumption made here. -/
structure IsMomentumCutoff (M : ℝ) (H : Space d → ℂ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H
  one : ∀ p, ‖p‖ ≤ M → H p = 1
  zero : ∀ p, 2 * M ≤ ‖p‖ → H p = 0

theorem IsMomentumCutoff.lib {M : ℝ} {H : Space d → ℂ} (h : IsMomentumCutoff M H) :
    NYSupplement.IsMomentumCutoff M H := ⟨h.smooth, h.one, h.zero⟩
theorem IsMomentumCutoff.ofLib {M : ℝ} {H : Space d → ℂ} (h : NYSupplement.IsMomentumCutoff M H) :
    IsMomentumCutoff M H := ⟨h.smooth, h.one, h.zero⟩

/-- The function `g` of the source: smooth, supported in `|x| ≤ 2`. The printed decay `ĝ(p) ≤ C (1 +
p²)^{-3}` follows, see `seed_decay`. -/
structure IsSeed (g : Space d → ℂ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g
  support : ∀ x, 2 < ‖x‖ → g x = 0

theorem IsSeed.lib {g : Space d → ℂ} (h : IsSeed g) : NYSupplement.IsSeed g :=
  ⟨h.smooth, h.support⟩

/-- The cutoff `φ_M = (g_λ * g_λ) h_M`, `λ = e^{M²}`, where `h_M` has the Fourier transform `H =
ĥ_M`. -/
def nyCutoff (g H : Space d → ℂ) (M : ℝ) (x : Space d) : ℂ :=
  (dilate g (Real.exp (M ^ 2)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] dilate g (Real.exp (M ^ 2))) x * ftInv H x

/-- One profile for all `M`: `ĥ_M(p) = χ(p/M)`. -/
def scaled (χ : Space d → ℂ) (M : ℝ) (p : Space d) : ℂ := χ (M⁻¹ • p)

/-- The moment `(2π)^{-d} ∫ |u| |ĝ(u)|² du`. -/
def seedMoment (g : Space d → ℂ) : ℝ := ((2 * Real.pi) ^ d)⁻¹ * ∫ u, ‖u‖ * ‖ft g u‖ ^ 2

/-- Section 6.1 (l. 1930-1932). The decomposition (6.15) implies stability (6.1) with `B = W₁(0)/2`.
-/
theorem stable_of_decomposition (W : Interaction d R) (D : Decomposition W) (n : ℕ)
    (x : Fin n → Space d) :
    -(D.W₁ 0 / 2) * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j) := by
  exact NYMomentum.stable_of_decomposition W.lib D.lib n x

/-- Section 6.1 (l. 1934-1943). Stability passes to the periodized interaction with the same
constant, if `L > 2R`. -/
theorem stable_periodic (W : Interaction d R) (hL : 2 * R < L) {B : ℝ}
    (hB : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) (hn : 2 ≤ n) (X : Config d L n) :
    -B * n ≤ pairPotential W X := by
  exact NYMomentum.stable_periodic W.lib hL hB hn X

/-- Corollary 6.1, grand-canonical (l. 1946-1963). For a stable `W ≢ 0`, homogeneous grand-canonical
Gibbs states exist, and their momentum measures satisfy the conclusions (5.3) and (5.4). -/
theorem c_gibbs_grand (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (hS : W.Stable)
    (hL : Tendsto Ls atTop atTop) (hR : ∀ j, 2 * R < Ls j) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    (α : Space d) :
    (∀ j, ∃ Γ, IsGrandCanonical (homK W (Ls j) β μ α) (isSelfAdjoint_homK W _ hβ μ α) Γ) ∧
    ∀ Γ : ∀ j, DensityMatrix d (Ls j),
      (∀ j, IsGrandCanonical (homK W (Ls j) β μ α) (isSelfAdjoint_homK W _ hβ μ α) (Γ j)) →
      LimitsBlowUp (fun j => (Γ j).momentumMeasure) ∧ CutBlowUp (fun j => (Γ j).momentumMeasure) := by
  obtain ⟨h1, h2⟩ := NYMomentum.c_gibbs_grand Ls hd W.lib hW hS hL hR hβ μ α
  exact ⟨fun j => (h1 j).elim fun Γ h => ⟨.ofLib Γ, h⟩, fun Γ h => h2 (fun j => (Γ j).lib) h⟩

/-- Corollary 6.1, canonical (l. 1946-1963). The same for canonical Gibbs states with density
tending to a positive limit. -/
theorem c_gibbs_canonical (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (hS : W.Stable)
    (hL : Tendsto Ls atTop atTop) (hR : ∀ j, 2 * R < Ls j) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    (α : Space d) (N : ℕ → ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hN : Tendsto (fun j => (N j : ℝ) / Ls j ^ d) atTop (𝓝 ρ)) :
    (∀ j, ∃ Γ, IsCanonical (homK W (Ls j) β μ α) (isSelfAdjoint_homK W _ hβ μ α) (N j) Γ) ∧
    ∀ Γ : ∀ j, DensityMatrix d (Ls j),
      (∀ j, IsCanonical (homK W (Ls j) β μ α) (isSelfAdjoint_homK W _ hβ μ α) (N j) (Γ j)) →
      LimitsBlowUp (fun j => (Γ j).momentumMeasure) ∧ CutBlowUp (fun j => (Γ j).momentumMeasure) := by
  obtain ⟨h1, h2⟩ := NYMomentum.c_gibbs_canonical Ls hd W.lib hW hS hL hR hβ μ α N hρ hN
  exact ⟨fun j => (h1 j).elim fun Γ h => ⟨.ofLib Γ, h⟩, fun Γ h => h2 (fun j => (Γ j).lib) h⟩

/-- (6.13) (l. 2072-2075). `⟨T⟩_t ≤ ⟨H + B𝒩⟩_t = ⟨H + B𝒩⟩₀`. -/
theorem e_conserved (W : Interaction d R) (hL : 2 * R < L) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) (Γ : DensityMatrix d L) (t : ℝ) :
    ENNReal.ofReal (L ^ d) * (Γ.evolve W t).kineticDensity ≤
        (Γ.evolve W t).expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) ∧
      (Γ.evolve W t).expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) =
        Γ.expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) := by
  exact NYMomentum.e_conserved W.lib hL hB hS Γ.lib t

/-- Section 6.1 (l. 2070-2076). For a stable `W`, bounds `cV ≤ ⟨𝒩⟩₀ ≤ CV` and `⟨H⟩₀ ≤ CV` suffice
for Theorem 5.1. Here `homK W L 1 (-B) 0` is `H + B𝒩 ≥ 0`, and given the bound on `⟨𝒩⟩₀` the bound
on `⟨H + B𝒩⟩₀` is the one on `⟨H⟩₀`. -/
theorem general_data (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space d,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j))
    (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j)) {c C : ℝ} (hc : 0 < c)
    (hN : ∀ j, ENNReal.ofReal c ≤ (Γ j).density ∧ (Γ j).density ≤ ENNReal.ofReal C)
    (hH : ∀ j, (Γ j).expect (homK W (Ls j) 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) ≤
      ENNReal.ofReal (C * Ls j ^ d))
    (t₀ τ : ℕ → ℝ) (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j) :
    LimitsBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) ∧
      CutBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) := by
  exact NYMomentum.general_data Ls hd W.lib hW hB hS hL (fun j => (Γ j).lib) hc hN hH t₀ τ hτ

/-- Section 6.2, after (6.16) (l. 2103-2105). For continuous `β₀` the variation (6.16) tends to
zero. -/
theorem variation_tendsto_zero {βs : ℝ} (hβ : 0 < βs) (m : Multipliers d 1 βs) (hc : Continuous m.β)
    (R : ℝ) (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hL : Tendsto Ls atTop atTop) :
    Tendsto (fun j => (m.scale (Ls j)).variation R) atTop (𝓝 0) := by
  exact NYMomentum.variation_tendsto_zero hβ m.lib hc R Ls hL

/-- Proposition 6.2 and Corollary 6.4 (l. 2108-2123, 2459-2470, 2670-2673). Local Gibbs states with
multipliers `(ζ₀, ξ₀, β₀)(x/L)`: if the variation (6.16) is eventually below some `ε_*`, or `W ≥ 0`,
then for large `L` the state exists and satisfies (6.17), its initial and its time-averaged momentum
measures satisfy (5.3) and (5.4), and the last two conclusions are Corollary 6.4: (6.41) at time
zero, and failure of (1.18) with constants independent of `K`. For constant multipliers, (6.41) at
time zero is the last statement of Example 7.2. `ε_*` depends only on `W`, its decomposition, `R`,
`d`, `β_*`. -/
theorem weak (hd : 1 ≤ d) (W : Interaction d R) (D : Decomposition W) {βs : ℝ} (hβ : 0 < βs) :
    ∃ εs > 0, ∀ (m : Multipliers d 1 βs) (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)],
      Tendsto Ls atTop atTop →
      (limsup (fun j => (m.scale (Ls j)).variation R) atTop < ENNReal.ofReal εs ∨
        ∀ x, 0 ≤ W.toFun x) →
      (∀ᶠ j in atTop, ∃ Γ, IsLocalGibbs hβ W (m.scale (Ls j)) Γ) ∧
      ∀ Γ : ∀ j, DensityMatrix d (Ls j),
        (∀ᶠ j in atTop, IsLocalGibbs hβ W (m.scale (Ls j)) (Γ j)) →
        (∃ c C : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ENNReal.ofReal c ≤ (Γ j).density ∧
          (Γ j).density ≤ ENNReal.ofReal C ∧
          ∀ t, ((Γ j).evolve W t).kineticDensity ≤ ENNReal.ofReal C) ∧
        (LimitsBlowUp (fun j => (Γ j).momentumMeasure) ∧
          CutBlowUp (fun j => (Γ j).momentumMeasure)) ∧
        (∀ t₀ τ : ℕ → ℝ, (∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j) →
          LimitsBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) ∧
          CutBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j))) ∧
        IteratedBlowUp (fun j => (Γ j).momentumMeasure) ∧
        ∀ T₀ > 0, ¬ ∃ c > 0, ∃ C : ℝ, ∀ K > 0,
          limsup (fun j => ⨆ t ∈ Set.Icc 0 (T₀ * Ls j), ∫⁻ p in {p | ‖p‖ ≤ K},
            ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂((Γ j).evolve W t).momentumMeasure) atTop
              ≤ ENNReal.ofReal C := by
  obtain ⟨εs, h0, h⟩ := NYMomentum.weak hd W.lib D.lib hβ
  refine ⟨εs, h0, fun m Ls _ hL hv => ?_⟩
  obtain ⟨h1, h2⟩ := h m.lib Ls hL hv
  refine ⟨h1.mono fun j h => h.elim fun Γ h => ⟨.ofLib Γ, h⟩, fun Γ hΓ => ?_⟩
  obtain ⟨h3, h4, h5, h6, h7⟩ := h2 (fun j => (Γ j).lib) hΓ
  exact ⟨h3, h4, h5, h6, h7⟩

/-- Section 6.2, discontinuous inverse temperature (l. 2383-2389). Interactions with the
decomposition (6.15) can take negative values. -/
theorem decomposable_negative (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∃ W : Interaction d R, Nonempty (Decomposition W) ∧ ∃ x, W.toFun x < 0 := by
  obtain ⟨W, h1, h2⟩ := NYMomentum.decomposable_negative hd hR
  exact ⟨.ofLib W, h1.map Decomposition.ofLib, h2⟩

/-- Section 6.2, discontinuous inverse temperature (l. 2380-2420). If `d ≥ 2` and `W` takes a
negative value, there are piecewise constant inverse temperatures, bounded below by one, for which
the partition function is infinite for every `L > 2R`. -/
theorem discontinuous_beta (hd : 2 ≤ d) (W : Interaction d R) (hneg : ∃ x, W.toFun x < 0) :
    ∃ (m : Multipliers d 1 1) (i : Fin d) (q : ℕ), 2 ≤ q ∧ m.ζ = 0 ∧ m.ξ = 0 ∧
      (∀ x, m.β x = if (rep x).ofLp i < 0 then 1 else (q : ℝ) ^ 2) ∧ ∀ (L : ℝ) [Fact (0 < L)], 2 * R < L →
      ∀ B : ∀ n, sector d L n →L[ℂ] sector d L n,
        (∀ n, IsNegExp (localK W (m.scale L) n) (isSelfAdjoint_localK one_pos W _ n) (B n)) →
        ∑' n, (B n).positiveTrace = ∞ := by
  obtain ⟨m, h⟩ := NYMomentum.discontinuous_beta hd W.lib hneg
  exact ⟨.ofLib m, h⟩

/-- Remark 6.3 (l. 2440-2445). `-∂₄ log Z_L = ⟨H⟩`; the energy is written as `⟨H + B𝒩⟩ - B⟨𝒩⟩`. -/
theorem energy_derivative (W : Interaction 3 R) (hL : 2 * R < L) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n ≥ 2, ∀ x : Fin n → Space 3,
      -B * n ≤ ∑ i, ∑ j ∈ Finset.Ioi i, W.toFun (x i - x j)) (l0 : ℝ) (l : Space 3) (logZ : ℝ → ℝ)
    (hZ : ∀ l4 (h4 : 0 < l4), IsPartition W L l0 l h4 (Real.exp (logZ l4))) {l4 : ℝ} (h4 : 0 < l4)
    (Γ : DensityMatrix 3 L)
    (hΓ : IsGrandCanonical (homK W L l4 (l0 / l4) (l4⁻¹ • l)) (isSelfAdjoint_homK W L h4 _ _) Γ) :
    (Summable fun k => Γ.N k) ∧ ∃ e, 0 ≤ e ∧
      Γ.expect (homK W L 1 (-B) 0) (isSelfAdjoint_homK W _ one_pos (-B) 0) = ENNReal.ofReal e ∧
      HasDerivAt logZ (-(e - B * ∑' k, Γ.N k)) l4 := by
  exact NYMomentum.energy_derivative W.lib hL hB hS l0 l logZ hZ h4 Γ.lib hΓ

/-- Remark 6.3 (l. 2423-2452). If the map from the multipliers to the conserved densities, the
gradient of `ψ = lim L^{-3} log Z_L` with a minus sign in the energy component, is continuous and
injective on an open set, then its inverse is continuous, and continuous densities in its image come
from continuous multipliers, for which (6.16) tends to zero. -/
theorem r_inverse (W : Interaction 3 R) (U : Set (ℝ × Space 3 × ℝ)) (hU : IsOpen U)
    (hpos : ∀ l ∈ U, 0 < l.2.2) (ψ : ℝ × Space 3 × ℝ → ℝ)
    (hψ : ∀ l (hl : l ∈ U), ∀ ε > 0, ∃ L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)], L₀ ≤ L → ∃ Z,
      IsPartition W L l.1 l.2.1 (hpos l hl) Z ∧ |(L ^ 3)⁻¹ * Real.log Z - ψ l| < ε)
    (G : ℝ × Space 3 × ℝ → ℝ × Space 3 × ℝ)
    (hG : ∀ l ∈ U, HasLineDerivAt ℝ ψ (G l).1 l (1, 0, 0) ∧
      (∀ i, HasLineDerivAt ℝ ψ ((G l).2.1 i) l (0, EuclideanSpace.single i 1, 0)) ∧
      HasLineDerivAt ℝ ψ (-(G l).2.2) l (0, 0, 1))
    (hc : ContinuousOn G U) (hinj : Set.InjOn G U) (u : Torus 3 1 → ℝ × Space 3 × ℝ)
    (hu : Continuous u) (huG : ∀ x, u x ∈ G '' U) :
    (∃ g : ℝ × Space 3 × ℝ → ℝ × Space 3 × ℝ, ContinuousOn g (G '' U) ∧ ∀ l ∈ U, g (G l) = l) ∧
    ∃ l : Torus 3 1 → ℝ × Space 3 × ℝ, Continuous l ∧ (∀ x, l x ∈ U ∧ G (l x) = u x) ∧
      ∃ βs > 0, ∃ m : Multipliers 3 1 βs, (∀ x, l x = (m.ζ x, m.ξ x, m.β x)) ∧
        ∀ (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)], Tendsto Ls atTop atTop →
          Tendsto (fun j => (m.scale (Ls j)).variation R) atTop (𝓝 0) := by
  obtain ⟨h1, l, h2, h3, βs, h4, m, h5⟩ := NYMomentum.r_inverse W.lib U hU hpos ψ hψ G hG hc hinj u hu huG
  exact ⟨h1, l, h2, h3, βs, h4, .ofLib m, h5⟩

/-- Corollary 6.4, measures of Theorem 5.1 (l. 2459-2470). For the measures of Theorem 5.1, the
truncated moments (6.41) diverge if the volume limit is taken before `K → ∞`. -/
theorem c_iterated_large (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0)
    (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ)
    (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j)
    (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) :
    IteratedBlowUp fun j => (Γ j).averagedMeasure W (t₀ j) (τ j) := by
  exact NYMomentum.c_iterated_large Ls hd W.lib hW hL (fun j => (Γ j).lib) t₀ τ hτ h.lib

/-- Section 7 (l. 2482). In the homogeneous free gas the occupation numbers are independent. -/
theorem free_independent (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d)
    (Γ : DensityMatrix d L)
    (hΓ : IsGrandCanonical (homK (freeInteraction d) L β μ α) (isSelfAdjoint_homK _ L hβ μ α) Γ)
    (S : Finset (Mode d)) :
    (ContinuousLinearMap.trace (Γ.op ∘L (S.toList.map (occupation L)).prod)).re =
      ∏ k ∈ S, Γ.N k := by
  exact NYMomentum.free_independent hd hβ μ α Γ.lib hΓ S

/-- Section 7 (l. 2482-2491). The homogeneous free gas: the Gibbs state exists, its occupations are
the Fermi-Dirac ones, and the Gaussian bound holds for `0 < c < β/2`, uniformly in `L ≥ 1`. -/
theorem homogeneous_free (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) :
    (∀ (L : ℝ) [Fact (0 < L)], ∃ Γ : DensityMatrix d L,
      IsGrandCanonical (homK (freeInteraction d) L β μ α) (isSelfAdjoint_homK _ L hβ μ α) Γ) ∧
    (∀ (L : ℝ) [Fact (0 < L)] (Γ : DensityMatrix d L),
      IsGrandCanonical (homK (freeInteraction d) L β μ α) (isSelfAdjoint_homK _ L hβ μ α) Γ →
      ∀ k, Γ.N k = 1 / (1 + Real.exp (β * (‖momentum L k‖ ^ 2 / 2 - ⟪α, momentum L k⟫_ℝ - μ)))) ∧
    (∀ c, 0 < c → c < β / 2 → ∃ C : ℝ, ∀ p : Space d,
      Real.exp (c * ‖p‖ ^ 2) * (1 / (1 + Real.exp (β * (‖p‖ ^ 2 / 2 - ⟪α, p⟫_ℝ - μ)))) ≤
        C * Real.exp (-(β / 2 - c) * ‖p‖ ^ 2 / 2)) ∧
    ∀ c, 0 < c → c < β / 2 → ∃ C : ℝ, ∀ (L : ℝ) [Fact (0 < L)] (Γ : DensityMatrix d L), 1 ≤ L →
      IsGrandCanonical (homK (freeInteraction d) L β μ α) (isSelfAdjoint_homK _ L hβ μ α) Γ →
      Γ.gaussian c ≤ ENNReal.ofReal C := by
  obtain ⟨h1, h2, h3, h4⟩ := NYMomentum.homogeneous_free hd hβ μ α
  exact ⟨fun L _ => (h1 L).elim fun Γ h => ⟨.ofLib Γ, h⟩, fun L _ Γ => h2 L Γ.lib, h3,
    fun c hc hc' => (h4 c hc hc').imp fun C h L _ Γ => h L Γ.lib⟩

/-- Proposition 7.1(i), (7.3) (l. 2494-2508). Free gas with nonconstant multipliers: the truncated
Gaussian moment converges to the phase-space integral, at all times; the time may depend on `L`. -/
theorem p_free_i (hd : 1 ≤ d) (hL : Tendsto Ls atTop atTop) {βs : ℝ} (hβ : 0 < βs)
    (m : Multipliers d 1 βs) (Γ : ∀ j, DensityMatrix d (Ls j))
    (hΓ : ∀ j, IsLocalGibbs hβ (freeInteraction d) (m.scale (Ls j)) (Γ j)) {K c : ℝ}
    (hK : 0 < K) (hc : 0 < c) (t : ℕ → ℝ) :
    Tendsto (fun j => ∫⁻ p in {p | ‖p‖ ≤ K}, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2))
        ∂((Γ j).evolve (freeInteraction d) (t j)).momentumMeasure) atTop
      (𝓝 (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ * ∫ p in {p : Space d | ‖p‖ ≤ K}, ∫ X : Torus d 1,
        Real.exp (c * ‖p‖ ^ 2) / (1 + Real.exp (symbolK m X p))))) := by
  exact NYMomentum.p_free_i Ls hd hL hβ m.lib (fun j => (Γ j).lib) hΓ hK hc t

/-- Proposition 7.1(i), "in particular" (l. 2508). Hence (1.18) holds for the free gas, for `0 < c <
β_*/2` and with a constant independent of `K`. -/
theorem p_free_introweak (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hd : 1 ≤ d)
    (hL : Tendsto Ls atTop atTop) {βs : ℝ} (hβ : 0 < βs) (m : Multipliers d 1 βs)
    (Γ : ∀ j, DensityMatrix d (Ls j))
    (hΓ : ∀ j, IsLocalGibbs hβ (freeInteraction d) (m.scale (Ls j)) (Γ j)) {c : ℝ} (hc : 0 < c)
    (hc' : c < βs / 2) :
    ∃ C : ℝ, ∀ T₀ > 0, ∀ K > 0, limsup (fun j => ⨆ t ∈ Set.Icc 0 (T₀ * Ls j), ∫⁻ p in {p | ‖p‖ ≤ K},
      ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂((Γ j).evolve (freeInteraction d) t).momentumMeasure)
        atTop ≤ ENNReal.ofReal C := by
  exact NYMomentum.p_free_introweak Ls hd hL hβ m.lib (fun j => (Γ j).lib) hΓ hc hc'

/-- Proposition 7.1(ii) (l. 2509-2512). If the free gas has a finite exponential moment at fixed
`L`, then each multiplier that is constant on an open set is constant. -/
theorem p_free_rigid {L : ℝ} [Fact (0 < L)] (hd : 1 ≤ d) {βs : ℝ} (hβ : 0 < βs)
    (m : Multipliers d 1 βs) (Γ : DensityMatrix d L)
    (hΓ : IsLocalGibbs hβ (freeInteraction d) (m.scale L) Γ) {a t : ℝ} (ha : 0 < a)
    (hM : (Γ.evolve (freeInteraction d) t).M a < ∞) {U : Set (Torus d 1)} (hU : IsOpen U)
    (hne : U.Nonempty) :
    (∀ z, (∀ᵐ x ∂volume.restrict U, m.ζ x = z) → ∀ᵐ x, m.ζ x = z) ∧
    (∀ z, (∀ᵐ x ∂volume.restrict U, m.ξ x = z) → ∀ᵐ x, m.ξ x = z) ∧
    (∀ z, (∀ᵐ x ∂volume.restrict U, m.β x = z) → ∀ᵐ x, m.β x = z) := by
  exact NYMomentum.p_free_rigid hd hβ m.lib Γ.lib hΓ ha hM hU hne

/-- Proposition 7.1(ii), smooth multipliers (l. 2512-2513). Under the same assumption, smooth
multipliers are real analytic. -/
theorem p_free_analytic (hd : 1 ≤ d) {βs : ℝ} (hβ : 0 < βs) (m : Multipliers d 1 βs)
    (Γ : DensityMatrix d L) (hΓ : IsLocalGibbs hβ (freeInteraction d) (m.scale L) Γ) {a t : ℝ}
    (ha : 0 < a) (hM : (Γ.evolve (freeInteraction d) t).M a < ∞)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift1 m.ζ) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift1 m.ξ) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift1 m.β)) :
    AnalyticOnNhd ℝ (lift1 m.ζ) Set.univ ∧ AnalyticOnNhd ℝ (lift1 m.ξ) Set.univ ∧
      AnalyticOnNhd ℝ (lift1 m.β) Set.univ := by
  exact NYMomentum.p_free_analytic hd hβ m.lib Γ.lib hΓ ha hM hs

/-- Example 7.2 (l. 2656-2674). The two limits do not commute: for constant `β₀`, `ξ₀ = 0` and a
smooth `ζ₀ ≠ 0` that vanishes on an open set, the limit `L → ∞` first gives a finite value, while at
fixed `L` every exponential and every Gaussian moment is infinite. -/
theorem ex_bump (hd : 1 ≤ d) (hL : Tendsto Ls atTop atTop) {βs : ℝ} (hβ : 0 < βs)
    (m : Multipliers d 1 βs) (hm : ∀ x, m.β x = βs) (hξ : m.ξ = 0)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin d → ℝ => m.ζ fun i => (x i : AddCircle (1 : ℝ)))
    (h0 : m.ζ ≠ 0) (hU : ∃ U : Set (Torus d 1), IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, m.ζ x = 0)
    (Γ : ∀ j, DensityMatrix d (Ls j))
    (hΓ : ∀ j, IsLocalGibbs hβ (freeInteraction d) (m.scale (Ls j)) (Γ j)) {c : ℝ} (hc : 0 < c)
    (hc' : c < βs / 2) :
    (∃ ℓ : ℝ → ℝ≥0∞, ∃ ℓ' < ∞, (∀ K > 0, Tendsto (fun j => ∫⁻ p in {p | ‖p‖ ≤ K},
        ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂(Γ j).momentumMeasure) atTop (𝓝 (ℓ K))) ∧
      Tendsto ℓ atTop (𝓝 ℓ')) ∧
    (∀ j, ∀ a > 0, (Γ j).M a = ∞) ∧ ∀ j, (Γ j).gaussian c = ∞ := by
  exact NYMomentum.ex_bump Ls hd hL hβ m.lib hm hξ hs h0 hU (fun j => (Γ j).lib) hΓ hc hc'

/-- Remark 7.3 (l. 2681-2700). For smooth `W` and fixed `L`, `n`, the canonical Gibbs state has all
polynomial moments. -/
theorem r_poly (hd : 1 ≤ d) (W : Interaction d R) (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W.toFun)
    {β : ℝ} (hβ : 0 < β) (n : ℕ) (Γ : DensityMatrix d L)
    (hΓ : IsCanonical (homK W L β 0 0) (isSelfAdjoint_homK W L hβ 0 0) n Γ) {r : ℝ} (hr : 0 < r) :
    ∑' k : Mode d, ENNReal.ofReal (‖momentum L k‖ ^ r * Γ.N k) < ∞ := by
  exact NYMomentum.r_poly hd W.lib hW hβ n Γ.lib hΓ hr

/-- Example 7.4, the recurrence (l. 2703-2732). Nonzero square summable solutions of the recurrence
satisfy `A^{-j}/(j!)² ≤ |c_j| ≤ A^j/(j!)²` for large `j`; all their exponential moments are finite
and all Gaussian ones infinite. -/
theorem ex_cos {L v E : ℝ} (hL : 0 < L) (hv : v ≠ 0) (c : ℕ → ℂ) (h0 : c 0 = 0) (hc : c ≠ 0)
    (hs : Summable fun j => ‖c j‖ ^ 2)
    (hrec : ∀ j : ℕ, 1 ≤ j → (((2 * Real.pi / L) ^ 2 * (j : ℝ) ^ 2 - E : ℝ) : ℂ) * c j =
      -(v / 2 : ℝ) * (c (j - 1) + c (j + 1))) :
    (∃ A > 1, ∀ᶠ j : ℕ in atTop, A⁻¹ ^ j / (j.factorial : ℝ) ^ 2 ≤ ‖c j‖ ∧
      ‖c j‖ ≤ A ^ j / (j.factorial : ℝ) ^ 2) ∧
    (∀ a > 0, Summable fun j : ℕ => Real.exp (a * j) * ‖c j‖ ^ 2) ∧
    (∀ b > 0, ¬ Summable fun j : ℕ => Real.exp (b * j ^ 2) * ‖c j‖ ^ 2) := by
  exact NYMomentum.ex_cos hL hv c h0 hc hs hrec

/-- Example 7.4, the operator (l. 2703-2732). The operator with potential `v cos(2π(x₁ - x₂)/L)` on
odd functions has an orthonormal basis of eigenfunctions with eigenvalues tending to infinity; the
coefficients of every eigenfunction satisfy the recurrence, and its exponential moments are finite,
its Gaussian ones infinite. -/
theorem ex_cos_operator {v : ℝ} (hv : v ≠ 0) :
    (∃ (b : ℕ → sector 1 L 2) (E : ℕ → ℝ), Orthonormal ℂ b ∧
      (Submodule.span ℂ (Set.range b)).topologicalClosure = relOdd L ∧ Tendsto E atTop atTop ∧
      ∀ j, IsCosEigen v (E j) (b j : L2 1 L 2)) ∧
    ∀ (ψ : relOdd L) (E : ℝ), ψ ≠ 0 → IsCosEigen v E ((ψ : sector 1 L 2) : L2 1 L 2) →
      (∀ c : ℕ → ℂ, (∀ j : ℕ, c j = coeff ((ψ : sector 1 L 2) : L2 1 L 2)
            (fun i _ => if i = 0 then (j : ℤ) else -(j : ℤ))) →
        c 0 = 0 ∧ c ≠ 0 ∧ (Summable fun j => ‖c j‖ ^ 2) ∧
        ∀ j : ℕ, 1 ≤ j → (((2 * Real.pi / L) ^ 2 * (j : ℝ) ^ 2 - E : ℝ) : ℂ) * c j =
          -(v / 2 : ℝ) * (c (j - 1) + c (j + 1))) ∧
      (∀ a > 0, expNormSq a ((ψ : sector 1 L 2) : L2 1 L 2) < ∞) ∧
      ∀ b > 0, ∑' K : Fin 2 → Mode 1, ENNReal.ofReal ((∑ j, Real.exp (b * ‖momentum L (K j)‖ ^ 2)) *
        ‖coeff ((ψ : sector 1 L 2) : L2 1 L 2) K‖ ^ 2) = ∞ := by
  exact NYMomentum.ex_cos_operator hv

/-- Example 7.5, the potential (l. 2734-2740). `W = φ * 1_{[-L/2, L/2]}` is an admissible
interaction with `R = L/2 + δ`, it is not zero, and `W_L = 1`. -/
theorem ex_box_exists {δ : ℝ} (hδ : 0 < δ) (hδL : δ < L / 2) (φ : ℝ → ℝ)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (h0 : ∀ x, 0 ≤ φ x) (hev : ∀ x, φ (-x) = φ x)
    (hint : ∫ x, φ x = 1) (hsupp : tsupport φ ⊆ Set.Icc (-δ) δ) :
    ∃ W : Interaction 1 (L / 2 + δ),
      (∀ x : Space 1, W.toFun x = ∫ y in Set.Icc (-(L / 2)) (L / 2), φ (x 0 - y)) ∧
      W.toFun ≠ 0 ∧ ∀ x, W.periodic L x = 1 := by
  obtain ⟨W, h⟩ := NYMomentum.ex_box_exists hδ hδL φ hs h0 hev hint hsupp
  exact ⟨.ofLib W, h⟩

/-- Example 7.5, the bound (l. 2741-2751). If `W_L = 1`, then `V_n = n(n-1)/2`, the Gibbs state
exists, `N_p ≤ e^{βμ - β|p|²/2}`, and the Gaussian bound holds for `c < β/2`. So `L > 2R` cannot be
dropped in Theorem 1.1. -/
theorem ex_box (W : Interaction 1 R) (h1 : ∀ x, W.periodic L x = 1) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    (∀ (n : ℕ) (X : Config 1 L n), pairPotential W X = (n.choose 2 : ℝ)) ∧
    (∃ Γ, IsGrandCanonical (homK W L β μ 0) (isSelfAdjoint_homK W L hβ μ 0) Γ) ∧
    ∀ Γ : DensityMatrix 1 L, IsGrandCanonical (homK W L β μ 0) (isSelfAdjoint_homK W L hβ μ 0) Γ →
      (∀ k, Γ.N k ≤ Real.exp (β * μ - β * ‖momentum L k‖ ^ 2 / 2)) ∧
      ∀ c, c < β / 2 → Γ.gaussian c < ∞ := by
  obtain ⟨h1, h2, h3⟩ := NYMomentum.ex_box W.lib h1 hβ μ
  exact ⟨h1, h2.elim fun Γ h => ⟨.ofLib Γ, h⟩, fun Γ => h3 Γ.lib⟩

/-- Section 7.3 (l. 2756-2764). Along a subsequence with a weak limit, `e^{bM} liminf_L ν_L(|p| > M)
→ ∞` as `M → ∞`. -/
theorem cutoff_liminf (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (hL : Tendsto Ls atTop atTop)
    (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ) (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j)
    (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) (s : ℕ → ℕ) (hs : StrictMono s)
    (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (hw : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p
      ∂(Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j))) atTop (𝓝 (∫ p, f p ∂ν))) :
    ∀ b > 0, Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) *
      liminf (fun j => (Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j)) {p | M < ‖p‖}) atTop)
        atTop (𝓝 ∞) := by
  exact NYMomentum.cutoff_liminf Ls hd W.lib hW hL (fun j => (Γ j).lib) t₀ τ hτ h.lib s hs ν hw

/-- Section 7.3 (l. 2765-2766). No `C, b > 0` and `M_i → ∞` satisfy `limsup_L ν_L(|p| > M_i) ≤ C
e^{-bM_i}` for all `i`; also along subsequences in `L`. -/
theorem no_exponential_subsequence (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (hL : Tendsto Ls atTop atTop)
    (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ) (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j)
    (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) (s : ℕ → ℕ) (hs : StrictMono s) :
    ¬ ∃ (C b : ℝ) (M : ℕ → ℝ), 0 < C ∧ 0 < b ∧ Tendsto M atTop atTop ∧
      ∀ i, limsup (fun j => (Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j)) {p | M i < ‖p‖}) atTop ≤
        ENNReal.ofReal (C * Real.exp (-b * M i)) := by
  exact NYMomentum.no_exponential_subsequence Ls hd W.lib hW hL (fun j => (Γ j).lib) t₀ τ hτ h.lib s hs

/-- Section 7.3 (l. 2771-2783). For functions with `|φ̂_M(p)| ≤ e^{-M²}` for `|p| ≥ 2M`, `e^{bM}`
times either error integral against a weak limit tends to infinity. -/
theorem cutoff_weight (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (hL : Tendsto Ls atTop atTop)
    (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ) (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j)
    (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) (s : ℕ → ℕ) (hs : StrictMono s)
    (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (hw : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p
      ∂(Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j))) atTop (𝓝 (∫ p, f p ∂ν)))
    (φ : ℝ → Space d → ℂ) (hφ : ∀ M p, 2 * M ≤ ‖p‖ → ‖φ M p‖ ≤ Real.exp (-M ^ 2)) (j : ℕ) {b : ℝ}
    (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (‖1 - φ M p‖ * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) ∧
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (|1 - ‖φ M p‖ ^ 2| * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) := by
  exact NYMomentum.cutoff_weight Ls hd W.lib hW hL (fun j => (Γ j).lib) t₀ τ hτ h.lib s hs ν hw φ hφ j hb

/-- Section 7.3 (l. 2784). At fixed volume the same holds at every time at which (1.14) holds. -/
theorem cutoff_weight_fixed {L : ℝ} [Fact (0 < L)] (W : Interaction d R) (Γ : DensityMatrix d L)
    (t : ℝ) (ht : ∀ b > 0, Tendsto (fun M : ℝ =>
      ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop (𝓝 ∞))
    (φ : ℝ → Space d → ℂ) (hφ : ∀ M p, 2 * M ≤ ‖p‖ → ‖φ M p‖ ≤ Real.exp (-M ^ 2)) (j : ℕ) {b : ℝ}
    (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (‖1 - φ M p‖ * ‖p‖ ^ j) ∂(Γ.evolve W t).momentumMeasure) atTop (𝓝 ∞) ∧
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (|1 - ‖φ M p‖ ^ 2| * ‖p‖ ^ j) ∂(Γ.evolve W t).momentumMeasure)
        atTop (𝓝 ∞) := by
  exact NYMomentum.cutoff_weight_fixed W.lib Γ.lib t ht φ hφ j hb

/-- Section 7.3 (l. 2775-2781). The two lower bounds for the cutoff error, for every function with
`|φ̂(p)| ≤ e^{-M²}` for `|p| ≥ 2M` and every power `|p|^j`. -/
theorem cutoff_lower (ν : Measure (Space d)) (φ : Space d → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ p, 2 * M ≤ ‖p‖ → ‖φ p‖ ≤ Real.exp (-M ^ 2)) (j : ℕ) :
    ENNReal.ofReal ((1 - Real.exp (-M ^ 2)) * (2 * M) ^ j) * ν {p | 2 * M < ‖p‖} ≤
      ∫⁻ p, ENNReal.ofReal (‖1 - φ p‖ * ‖p‖ ^ j) ∂ν ∧
    ENNReal.ofReal ((1 - Real.exp (-2 * M ^ 2)) * (2 * M) ^ j) * ν {p | 2 * M < ‖p‖} ≤
      ∫⁻ p, ENNReal.ofReal (|1 - ‖φ p‖ ^ 2| * ‖p‖ ^ j) ∂ν := by
  exact NYMomentum.cutoff_lower ν φ hM hφ j

/-- Section 7.3 (l. 2786-2796). The two integrals of the field derivatives over the torus, for
finitely many modes; smearing both fields inserts the factor `|φ̂|²`. -/
theorem current_smeared (S : Finset (Mode d)) (w : Mode d → ℂ) (i : Fin d) :
    ∫ x : Torus d L, (gradField L S w i x).adjoint ∘L lapField L S w x =
      ∑ k ∈ S, (Complex.I * ((‖w k‖ ^ 2 * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 : ℝ) : ℂ)) •
        occupation L k ∧
    ∫ x : Torus d L, kineticCurrent L S w i x =
      ∑ k ∈ S, ((1 / 2 * ‖w k‖ ^ 2 * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 : ℝ) : ℂ) •
        occupation L k := by
  exact NYMomentum.current_smeared S w i

/-- Section 7.3 (l. 2797-2804). If the third moment is finite, the sum over all modes converges
absolutely and gives the mean error of the kinetic current; it vanishes for symmetric occupations
and a real even cutoff. -/
theorem current_error (Γ : DensityMatrix d L) (i : Fin d) (φ : Space d → ℂ)
    {M : ℝ} (hφ : ∀ p, 2 * M ≤ ‖p‖ → ‖φ p‖ ≤ Real.exp (-M ^ 2))
    (h3 : ∑' k : Mode d, ENNReal.ofReal (‖momentum L k‖ ^ 3 * Γ.N k) < ∞) :
    (Summable fun k : Mode d =>
      (1 - ‖φ (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k) ∧
    Tendsto (fun S : Finset (Mode d) => ((L ^ d)⁻¹ : ℂ) * ∫ x : Torus d L, ContinuousLinearMap.trace
        (Γ.op ∘L (kineticCurrent L S 1 i x - kineticCurrent L S (fun k => φ (momentum L k)) i x)))
      atTop (𝓝 ((1 / 2 * (L ^ d)⁻¹ * ∑' k : Mode d,
        (1 - ‖φ (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k : ℝ) : ℂ)) ∧
    ((∀ k, Γ.N (-k) = Γ.N k) → (∀ p, φ (-p) = φ p) → (∀ p, (φ p).im = 0) →
      ∑' k : Mode d,
        (1 - ‖φ (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k = 0) := by
  exact NYMomentum.current_error Γ.lib i φ hφ h3

/-- Section 7.3 (l. 2805-2811). The current tested against a smooth function `g`, for finitely many
modes. -/
theorem current_tested (Γ : DensityMatrix d L) (S : Finset (Mode d)) (i : Fin d) (g : Torus d L → ℂ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin d → ℝ => g fun i => (x i : AddCircle L)) :
    ∫ x : Torus d L, g x * ContinuousLinearMap.trace
        (Γ.op ∘L (gradField L S 1 i x).adjoint ∘L lapField L S 1 x) =
      Complex.I * ∑ p ∈ S, ∑ q ∈ S, (((momentum L p).ofLp i * ‖momentum L q‖ ^ 2 : ℝ) : ℂ) *
        (((L ^ d)⁻¹ : ℂ) * ∫ x : Torus d L, g x * ∏ i, AddCircle.fourier (q i - p i) (x i)) *
        ContinuousLinearMap.trace (Γ.op ∘L
          (annihilation (memLp_planeWave1 (L := L) p).toLp).adjoint ∘L
            annihilation (memLp_planeWave1 (L := L) q).toLp) := by
  exact NYMomentum.current_tested Γ.lib S i g hg

/-- Section 7.3 (l. 2812). The terms with `p ≠ q` can contribute: an example with a nonzero sum. -/
theorem current_offdiagonal (hd : 1 ≤ d) : ∃ (Γ : DensityMatrix d L) (g : Torus d L → ℂ) (i : Fin d)
    (S : Finset (Mode d)),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin d → ℝ => g fun i => (x i : AddCircle L)) ∧
    ∑ p ∈ S, ∑ q ∈ S.erase p, (((momentum L p).ofLp i * ‖momentum L q‖ ^ 2 : ℝ) : ℂ) *
        (((L ^ d)⁻¹ : ℂ) * ∫ x : Torus d L, g x * ∏ i, AddCircle.fourier (q i - p i) (x i)) *
        ContinuousLinearMap.trace (Γ.op ∘L
          (annihilation (memLp_planeWave1 (L := L) p).toLp).adjoint ∘L
            annihilation (memLp_planeWave1 (L := L) q).toLp) ≠ 0 := by
  obtain ⟨Γ, h⟩ := NYMomentum.current_offdiagonal hd (L := L)
  exact ⟨.ofLib Γ, h⟩

/-- NY, p. 20. The function `h_M = ftInv ĥ_M` has the Fourier transform `ĥ_M`. -/
theorem ft_ftInv {M : ℝ} {H : Space d → ℂ} (hH : IsMomentumCutoff M H) (p : Space d) : ft (ftInv H) p = H p := by
  exact NYSupplement.ft_ftInv hH.lib p

/-- NY, p. 20. The decay which the source requires of `ĝ` holds for every smooth `g` supported in
`|x| ≤ 2`. -/
theorem seed_decay {g : Space d → ℂ} (hg : IsSeed g) : ∃ C : ℝ, ∀ p, ‖ft g p‖ ≤ C * ((1 + ‖p‖ ^ 2) ^ 3)⁻¹ := by
  exact NYSupplement.seed_decay hg.lib

/-- NY, p. 20. The moment in the constant of `cutoff_bound` is a convergent integral. -/
theorem seedMoment_integrable {g : Space d → ℂ} (hg : IsSeed g) : Integrable fun u => ‖u‖ * ‖ft g u‖ ^ 2 := by
  exact NYSupplement.seedMoment_integrable hg.lib

/-- NY, p. 20, property 1 for `|p| ≥ 2M`. `|φ̂_M(p)| ≤ K · m(g) · e^{-M²}` for `|p| ≥ 2M`, if `ĥ_M`
has the Lipschitz constant `K`; `m(g)` is `seedMoment g`. -/
theorem cutoff_bound {g : Space d → ℂ} (hg : IsSeed g) {M : ℝ} {H : Space d → ℂ} (hH : IsMomentumCutoff M H)
    {K : NNReal} (hK : LipschitzWith K H) {p : Space d} (hp : 2 * M ≤ ‖p‖) :
    ‖ft (nyCutoff g H M) p‖ ≤ K * seedMoment g * Real.exp (-M ^ 2) := by
  exact NYSupplement.cutoff_bound hg.lib hH.lib hK hp

/-- NY, p. 20, property 1 for `|p| ≥ 2M`. The printed bound `|φ̂_M(p)| ≤ e^{-M²}` for `ĥ_M(p) =
χ(p/M)` and every `M > 0` with `M ≥ Lip(χ) · m(g)`. -/
theorem cutoff_bound_scaled {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ)
    {K : NNReal} (hK : LipschitzWith K χ) {M : ℝ} (hM : 0 < M) (hKM : K * seedMoment g ≤ M) {p : Space d}
    (hp : 2 * M ≤ ‖p‖) :
    ‖ft (nyCutoff g (scaled χ M) M) p‖ ≤ Real.exp (-M ^ 2) := by
  exact NYSupplement.cutoff_bound_scaled hg.lib hχ.lib hK hM hKM hp

/-- NY, p. 20, property 1 for `|p| ≥ 2M`. The printed bound for one fixed profile, `ĥ_M(p) =
χ(p/M)`, and all large `M`. -/
theorem cutoff_bound_eventually {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) :
    ∃ M₀ > 0, ∀ M ≥ M₀, IsMomentumCutoff M (scaled χ M) ∧
      ∀ p, 2 * M ≤ ‖p‖ → ‖ft (nyCutoff g (scaled χ M) M) p‖ ≤ Real.exp (-M ^ 2) := by
  obtain ⟨M₀, h0, h⟩ := NYSupplement.cutoff_bound_eventually hg.lib hχ.lib
  exact ⟨M₀, h0, fun M hM => ⟨.ofLib (h M hM).1, (h M hM).2⟩⟩

/-- NY, p. 20, property 1 for `|p| ≥ 2M`. The construction alone does not give the printed bound:
for every real even `g ≠ 0` there is `c > 0` such that for every large `M` some admissible smooth
`ĥ_M` with values in `[0, 1]` has `|φ̂_M(p)| ≥ c > e^{-M²}` at a point with `|p| = 2M`. -/
theorem cutoff_bound_fails (hd : 1 ≤ d) {g : Space d → ℂ} (hg : IsSeed g) (hr : ∀ x, (g x).im = 0)
    (he : ∀ x, g (-x) = g x) (h0 : g ≠ 0) :
    ∃ c > 0, ∃ M₀ > 0, ∀ M ≥ M₀, Real.exp (-M ^ 2) < c ∧ ∃ H : Space d → ℂ, IsMomentumCutoff M H ∧
      (∀ p, (H p).im = 0 ∧ 0 ≤ (H p).re ∧ (H p).re ≤ 1) ∧ ∃ p, ‖p‖ = 2 * M ∧ c ≤ ‖ft (nyCutoff g H M) p‖ := by
  obtain ⟨c, hc, M₀, h0, h⟩ := NYSupplement.cutoff_bound_fails hd hg.lib hr he h0
  exact ⟨c, hc, M₀, h0, fun M hM => ⟨(h M hM).1, (h M hM).2.imp fun H h => ⟨.ofLib h.1, h.2⟩⟩⟩

/-- Section 7.3 with the cutoff of NY, p. 20 (l. 2771-2783). `cutoff_weight` for `φ_M` built from
one profile, `ĥ_M(p) = χ(p/M)`; the bound on `φ̂_M` is proved, not assumed. -/
theorem ny_cutoff_weight {R : ℝ} (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)] (hd : 1 ≤ d) (W : Interaction d R)
    (hW : W.toFun ≠ 0)
    (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ)
    (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j) (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j))
    (s : ℕ → ℕ) (hs : StrictMono s) (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (hw : ∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p
      ∂(Γ (s j)).averagedMeasure W (t₀ (s j)) (τ (s j))) atTop (𝓝 (∫ p, f p ∂ν)))
    {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (‖1 - ft (nyCutoff g (scaled χ M) M) p‖ * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) ∧
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (|1 - ‖ft (nyCutoff g (scaled χ M) M) p‖ ^ 2| * ‖p‖ ^ j) ∂ν) atTop (𝓝 ∞) := by
  exact NYSupplement.ny_cutoff_weight Ls hd W.lib hW hL (fun j => (Γ j).lib) t₀ τ hτ h.lib s hs ν hw hg.lib hχ.lib j hb

/-- Section 7.3 with the cutoff of NY, p. 20 (l. 2784). `cutoff_weight_fixed` for the same cutoff.
-/
theorem ny_cutoff_weight_fixed {R L : ℝ} [Fact (0 < L)] (W : Interaction d R) (Γ : DensityMatrix d L)
    (t : ℝ) (ht : ∀ b > 0, Tendsto (fun M : ℝ =>
      ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop (𝓝 ∞))
    {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (‖1 - ft (nyCutoff g (scaled χ M) M) p‖ * ‖p‖ ^ j) ∂(Γ.evolve W t).momentumMeasure) atTop (𝓝
      ∞) ∧
    Tendsto (fun M => ENNReal.ofReal (Real.exp (b * M)) *
      ∫⁻ p, ENNReal.ofReal (|1 - ‖ft (nyCutoff g (scaled χ M) M) p‖ ^ 2| * ‖p‖ ^ j) ∂(Γ.evolve W t).momentumMeasure)
        atTop (𝓝 ∞) := by
  exact NYSupplement.ny_cutoff_weight_fixed W.lib Γ.lib t ht hg.lib hχ.lib j hb

/-- Section 7.3 with the cutoff of NY, p. 20 (l. 2797-2804). `current_error` for the same cutoff.
The threshold for `M` depends only on `g` and `χ`; for real even `g`, `χ` and symmetric occupations
the error vanishes. -/
theorem ny_current_error {g χ : Space d → ℂ} (hg : IsSeed g) (hχ : IsMomentumCutoff 1 χ) :
    ∃ M₀ > 0, ∀ M ≥ M₀, ∀ (L : ℝ) [Fact (0 < L)] (Γ : DensityMatrix d L) (i : Fin d),
      ∑' k : Mode d, ENNReal.ofReal (‖momentum L k‖ ^ 3 * Γ.N k) < ∞ →
      (Summable fun k : Mode d =>
        (1 - ‖ft (nyCutoff g (scaled χ M) M) (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N
        k) ∧
      Tendsto (fun S : Finset (Mode d) => ((L ^ d)⁻¹ : ℂ) * ∫ x : Torus d L, ContinuousLinearMap.trace
          (Γ.op ∘L (kineticCurrent L S 1 i x -
            kineticCurrent L S (fun k => ft (nyCutoff g (scaled χ M) M) (momentum L k)) i x)))
        atTop (𝓝 ((1 / 2 * (L ^ d)⁻¹ * ∑' k : Mode d,
          (1 - ‖ft (nyCutoff g (scaled χ M) M) (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k
          : ℝ) : ℂ)) ∧
      ((∀ k, Γ.N (-k) = Γ.N k) → (∀ x, (g x).im = 0 ∧ g (-x) = g x) → (∀ p, (χ p).im = 0 ∧ χ (-p) = χ p) →
        ∑' k : Mode d,
          (1 - ‖ft (nyCutoff g (scaled χ M) M) (momentum L k)‖ ^ 2) * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 * Γ.N k
          = 0) := by
  obtain ⟨M₀, h0, h⟩ := NYSupplement.ny_current_error hg.lib hχ.lib
  exact ⟨M₀, h0, fun M hM L _ Γ => h M hM L Γ.lib⟩

end NYMomentumComparator

end
