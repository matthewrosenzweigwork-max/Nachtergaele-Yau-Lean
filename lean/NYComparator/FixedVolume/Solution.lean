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
public import NYMomentum.Frozen.AssumptionIStanding
public import NYMomentum.Frozen.AveragedDerivative
public import NYMomentum.Frozen.AveragedMeasureMass
public import NYMomentum.Frozen.AveragedMeasureStationary
public import NYMomentum.Frozen.CNY
public import NYMomentum.Frozen.CNYLocal
public import NYMomentum.Frozen.CompactResolventLocalK
public import NYMomentum.Frozen.CompareWeights
public import NYMomentum.Frozen.ContinuousMultipliers
public import NYMomentum.Frozen.CorUnique
public import NYMomentum.Frozen.CorUniqueSup
public import NYMomentum.Frozen.EFourier
public import NYMomentum.Frozen.EPositivity
public import NYMomentum.Frozen.ExistsLocalGibbsOfNonneg
public import NYMomentum.Frozen.HomogeneousInfinite
public import NYMomentum.Frozen.LAnalytic
public import NYMomentum.Frozen.LJets
public import NYMomentum.Frozen.LPair
public import NYMomentum.Frozen.LemSpread
public import NYMomentum.Frozen.LemTwo
public import NYMomentum.Frozen.LocalFormClosed
public import NYMomentum.Frozen.LocalFormEquiv
public import NYMomentum.Frozen.LocalFormLower
public import NYMomentum.Frozen.LocalFormLowerNonneg
public import NYMomentum.Frozen.MainI
public import NYMomentum.Frozen.MainIStationary
public import NYMomentum.Frozen.MainIi
public import NYMomentum.Frozen.NoPowerLaw
public import NYMomentum.Frozen.OccupationFourier
public import NYMomentum.Frozen.OneParticle
public import NYMomentum.Frozen.PeriodicEq
public import NYMomentum.Frozen.PotentialSymmetrized
public import NYMomentum.Frozen.RLiteral
public import NYMomentum.Frozen.RLiteralPlancherel
public import NYMomentum.Frozen.RPrescribe
public import NYMomentum.Frozen.RSparseExample
public import NYMomentum.Frozen.RSparseUncountable
public import NYMomentum.Frozen.RStatic
public import NYMomentum.Frozen.ScatteringTail
public import NYMomentum.Frozen.ShrinkingInterval
public import NYMomentum.Frozen.TLarge
public import NYMomentum.Frozen.TightOfKinetic
public import NYMomentum.Frozen.TimeI
public import NYMomentum.Frozen.TimeIi
public import NYMomentum.Frozen.TimeIiStationary
public import NYMomentum.Frozen.TraceLocalK
public import NYMomentum.Frozen.TraceLocalKLe
public import NYMomentum.Frozen.TruncatedLeGaussian
public import NYMomentum.Frozen.TwoParticleEigenfunction
public import NYMomentum.Frozen.TwoParticleOdd
public import NYMomentum.Frozen.WeakEquationAllTests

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

/-- The derivative in the `i`-th coordinate of the `j`-th particle. -/
def partialD (j : Fin n) (i : Fin d) (f : (Fin n → Fin d → ℝ) → ℂ) (x : Fin n → Fin d → ℝ) : ℂ :=
  lineDeriv ℝ f x (Pi.single j (Pi.single i 1))

/-- A real point as a point of `ℂ^D`. -/
abbrev realPt {D : ℕ} (y : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  WithLp.toLp 2 fun i => (y i : ℂ)

/-- The tube of all `z ∈ ℂ^D` with `|Im z| < τ`. -/
def tube (D : ℕ) (τ : ℝ) : Set (EuclideanSpace ℂ (Fin D)) :=
  {z | ‖(WithLp.toLp 2 fun i => (z i).im : EuclideanSpace ℝ (Fin D))‖ < τ}

/-- Holomorphy on the tube and `|B| ≤ C_K e^{C_K M}` on compact sets `K`, with `C_K = G K`. -/
structure ExpGrowth {D : ℕ} (τ : ℝ) (G : Set (EuclideanSpace ℂ (Fin D)) → ℝ) (M : ℝ)
    (B : EuclideanSpace ℂ (Fin D) → ℂ) : Prop where
  holo : DifferentiableOn ℂ B (tube D τ)
  growth : ∀ K ⊆ tube D τ, IsCompact K → ∀ z ∈ K, ‖B z‖ ≤ G K * Real.exp (G K * M)

theorem ExpGrowth.lib {D : ℕ} {τ : ℝ} {G : Set (EuclideanSpace ℂ (Fin D)) → ℝ} {M : ℝ}
    {B : EuclideanSpace ℂ (Fin D) → ℂ} (h : ExpGrowth τ G M B) : NYMomentum.ExpGrowth τ G M B :=
  ⟨h.holo, h.growth⟩

/-- A Fourier mode, `k ∈ ℤ^d`; its momentum is `2πk/L`. -/
abbrev Mode (d : ℕ) := Fin d → ℤ

/-- Euclidean space `ℝ^d`, for positions and momenta. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The torus `Λ_L = ℝ^d / (Lℤ)^d`, with Lebesgue measure of mass `L^d`. -/
abbrev Torus (d : ℕ) (L : ℝ) := Fin d → AddCircle L

/-- Positions `X = (x₁, …, xₙ)` of `n` particles on the torus. -/
abbrev Config (d : ℕ) (L : ℝ) (n : ℕ) := Fin n → Torus d L

/-- Continuous functions of compact support on `ℝ^d`. -/
abbrev Cc (d : ℕ) := {f : Space d → ℂ // Continuous f ∧ HasCompactSupport f}

/-- Smooth functions of compact support on `ℝ^d`. -/
abbrev CcSmooth (d : ℕ) :=
  {f : Space d → ℂ // ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f}

/-- The Laplacian `Δf`, as a function of compact support. -/
def CcSmooth.lap (f : CcSmooth d) : Cc d := ⟨Laplacian.laplacian f.1, ⟨by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have h : Continuous (iteratedFDeriv ℝ 2 f.1) :=
      (f.2.1.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).continuous_iteratedFDeriv le_rfl
    exact continuous_finsetSum _ fun i _ => h.eval_const _, by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine (f.2.2.iteratedFDeriv (𝕜 := ℝ) 2).mono fun x hx => ?_
    by_contra h0
    exact hx (by simp [Function.notMem_support.mp h0])⟩⟩

/-- A smooth function of compact support is continuous of compact support. -/
def CcSmooth.toCc (f : CcSmooth d) : Cc d := ⟨f.1, f.2.1.continuous, f.2.2⟩

/-- The divergence (5.4): for every `a > 0` and every sequence `M_j → ∞`, `∫_{|p| ≤ M_j} e^{a|p|}
dμ_j → ∞`. -/
def CutBlowUp (μ : ℕ → Measure (Space d)) : Prop :=
  ∀ a > 0, ∀ M : ℕ → ℝ, Tendsto M atTop atTop →
    Tendsto (fun j => ∫⁻ p in {p | ‖p‖ ≤ M j}, ENNReal.ofReal (Real.exp (a * ‖p‖)) ∂μ j) atTop (𝓝 ∞)

/-- A mollifier: nonnegative, even, smooth, of compact support, with integral one. -/
structure Mollifier (d : ℕ) where
  toFun : Space d → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) toFun
  compact : HasCompactSupport toFun
  nonneg : ∀ x, 0 ≤ toFun x
  even : ∀ x, toFun (-x) = toFun x
  integral : ∫ x, toFun x = 1

/-- The same mollifier in the library. -/
def Mollifier.lib (φ : Mollifier d) : NYMomentum.Mollifier d :=
  ⟨φ.toFun, φ.smooth, φ.compact, φ.nonneg, φ.even, φ.integral⟩

/-- `x ↦ η^{-d} φ((x - z)/η)`. -/
def Mollifier.at (φ : Mollifier d) (η : {η : ℝ // 0 < η}) (z : Space d) : Cc d :=
  ⟨fun x => (((η.1 ^ d)⁻¹ * φ.toFun (η.1⁻¹ • (x - z)) : ℝ) : ℂ), ⟨by
    refine Complex.continuous_ofReal.comp (continuous_const.mul (φ.smooth.continuous.comp ?_))
    fun_prop, by
    have h : HasCompactSupport fun x => φ.toFun (η.1⁻¹ • (x - z)) := by
      have e : (fun x : Space d => φ.toFun (η.1⁻¹ • (x - z))) =
          φ.toFun ∘ ((Homeomorph.subRight z).trans (Homeomorph.smulOfNeZero η.1⁻¹ (inv_ne_zero η.2.ne'))) := rfl
      rw [e]; exact φ.compact.comp_homeomorph _
    exact (h.mul_left).comp_left Complex.ofReal_zero⟩⟩

/-- `r₁ = 2`, `r_{j+1} = r_j³` (indexed from 0 here). -/
def sparseR : ℕ → ℝ
  | 0 => 2
  | j + 1 => sparseR j ^ 3

/-- The measure `∑_j e^{-r_j²} δ_{r_{j+1}}` of Remark 1.4. -/
def sparseMeasure : Measure ℝ :=
  Measure.sum fun j => ENNReal.ofReal (Real.exp (-sparseR j ^ 2)) • Measure.dirac (sparseR (j + 1))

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

/-- Products of smeared fields: the letter `(true, f)` stands for `a(f)^*`, `(false, f)` for `a(f)`.
-/
abbrev Word (d : ℕ) := List (Bool × Cc d)

/-- The two-particle function `θ(a(g₁)^* a(g₂)^* a(f₂) a(f₁))` of a functional `θ` on words. -/
def pairFn (θ : Word d → ℂ) (f₁ f₂ g₁ g₂ : Cc d) : ℂ :=
  θ [(true, g₁), (true, g₂), (false, f₂), (false, f₁)]

/-- The kinetic term `K_θ` of the static equation. -/
def kinTerm (θ : Word d → ℂ) (f₁ f₂ g₁ g₂ : CcSmooth d) : ℂ :=
  (1 / 2 : ℂ) * (-pairFn θ f₁.lap f₂.toCc g₁.toCc g₂.toCc - pairFn θ f₁.toCc f₂.lap g₁.toCc g₂.toCc
    + pairFn θ f₁.toCc f₂.toCc g₁.lap g₂.toCc + pairFn θ f₁.toCc f₂.toCc g₁.toCc g₂.lap)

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

/-- Used in `Fock`-space constructions: the `n`-particle space is closed, hence complete. -/
theorem isClosed_sector : IsClosed (sector d L n : Set (L2 d L n)) := by
  exact NYMomentum.isClosed_sector

instance : CompleteSpace (sector d L n) := isClosed_sector.completeSpace_coe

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

/-- Assumption I of Nachtergaele and Yau: `W` is radial, of class `C¹`, and has the decomposition
(6.15). -/
structure AssumptionI (W : Interaction 3 R) : Prop where
  radial : ∀ x y, ‖x‖ = ‖y‖ → W.toFun x = W.toFun y
  contDiff : ContDiff ℝ 1 W.toFun
  decomp : Nonempty (Decomposition W)

theorem AssumptionI.lib {W : Interaction 3 R} (h : AssumptionI W) : NYMomentum.AssumptionI W.lib :=
  ⟨h.radial, h.contDiff, h.decomp.map Decomposition.lib⟩

/-- `‖Q_M ψ‖²`: the mass of `ψ̂` on modes with `max_j |pⱼ| > M`. -/
def highMass (ψ : L2 d L n) (M : ℝ) : ℝ≥0∞ :=
  ∑' K : {K : Fin n → Mode d // ∃ j, M < ‖momentum L (K j)‖}, ENNReal.ofReal (‖coeff ψ K‖ ^ 2)

/-- `Dψ j i` is `P_{j,i} ψ`, `P = -i∇`, in Fourier coefficients; so `ψ ∈ H¹`. -/
def IsMomentum (ψ : L2 d L n) (Dψ : Fin n → Fin d → L2 d L n) : Prop :=
  ∀ j i K, coeff (Dψ j i) K = ((momentum L (K j)).ofLp i : ℂ) * coeff ψ K

/-- A function on `Λⁿ` as a periodic function on `ℝ^{nd}`. -/
def lift (f : Config d L n → ℂ) (x : Fin n → Fin d → ℝ) : ℂ := f fun j i => (x j i : AddCircle L)

/-- `f` is jointly real analytic on `Λⁿ`. -/
def IsAnalytic (f : Config d L n → ℂ) : Prop := AnalyticOnNhd ℝ (lift f) Set.univ

/-- The row `𝒥f = (Δ₁f, …, Δₙf, ∇₁f, …, ∇ₙf, f)` of (3.8). -/
def jet (f : Config d L n → ℂ) (x : Fin n → Fin d → ℝ) : Fin n ⊕ (Fin n × Fin d) ⊕ Unit → ℂ
  | .inl j => ∑ i, partialD j i (partialD j i (lift f)) x
  | .inr (.inl (j, i)) => partialD j i (lift f) x
  | .inr (.inr ()) => lift f x

/-- `x ↦ ∫ φ(X)|_{xⱼ = x} ∏_{i≠j} dxᵢ`. -/
def marginal (j : Fin n) (φ : Config d L n → ℂ) (x : Config d L 1) : ℂ :=
  (((L ^ d)⁻¹ : ℝ) : ℂ) * ∫ Y : Config d L n, φ (Function.update Y j (x 0))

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

/-- The configuration `(c + r/2, c - r/2)` of two particles. -/
def rel (L : ℝ) (c : Torus d L) (r : Space d) : Config d L 2 :=
  ![fun i => c i + ((r i / 2 : ℝ) : AddCircle L), fun i => c i - ((r i / 2 : ℝ) : AddCircle L)]

/-- A family of (unbounded) operators, one on each `n`-particle space. -/
abbrev SectorOps (d : ℕ) (L : ℝ) [Fact (0 < L)] := ∀ n, sector d L n →ₗ.[ℂ] sector d L n

/-- Smooth functions on `Λⁿ`. -/
def Test (d : ℕ) (L : ℝ) (n : ℕ) : Submodule ℂ (Config d L n → ℂ) where
  carrier := {φ | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift φ)}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact ContDiff.add (f := lift a) (g := lift b) ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact contDiff_const (c := (0 : ℂ))
  smul_mem' c a h := by
    simp only [Set.mem_ofPred_eq] at *
    exact ContDiff.const_smul (f := lift a) c h

/-- Distributions on `Λⁿ`: linear functionals bounded by finitely many derivatives. -/
structure Dist (d : ℕ) (L : ℝ) (n : ℕ) where
  toFun : Test d L n →ₗ[ℂ] ℂ
  bound : ∃ (N : ℕ) (C : ℝ), ∀ φ : Test d L n, ∀ S : ℝ,
    (∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (lift φ.1) x‖ ≤ S) → ‖toFun φ‖ ≤ C * S

/-- The same distribution in the library. -/
def Dist.lib {L : ℝ} (q : Dist d L n) : NYMomentum.Dist d L n := ⟨q.toFun, q.bound⟩

/-- Used in `l_pair`: the marginal of a smooth function is smooth. -/
theorem marginal_mem (j : Fin n) {φ : Config d L n → ℂ} (h : φ ∈ Test d L n) :
    marginal j φ ∈ Test d L 1 := by
  exact NYMomentum.marginal_mem j h

/-- Used in `l_pair`: an analytic function times a smooth one is smooth. -/
theorem mul_mem_test {D φ : Config d L n → ℂ} (hD : IsAnalytic D) (h : φ ∈ Test d L n) :
    D * φ ∈ Test d L n := by
  exact NYMomentum.mul_mem_test hD h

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

/-- Vectors of Fock space with particle number in `S`. -/
def sectorSet (d : ℕ) (L : ℝ) [Fact (0 < L)] (S : Set ℕ) : Submodule ℂ (Fock d L) :=
  ⨅ n ∈ Sᶜ, LinearMap.ker (lp.evalCLM ℂ (fun n : ℕ => sector d L n) 2 n).toLinearMap

/-- The standing assumption (1.5) that is not part of `Interaction`: `d ≥ 1`, `W ≢ 0`, `L > 2R`. -/
structure Standing (W : Interaction d R) (L : ℝ) : Prop where
  dim : 1 ≤ d
  ne_zero : W.toFun ≠ 0
  range : 2 * R < L

theorem Standing.lib {W : Interaction d R} {L : ℝ} (h : Standing W L) :
    NYMomentum.Standing W.lib L :=
  ⟨h.dim, h.ne_zero, h.range⟩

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

/-- Used in `sectorProj`: this subspace is closed, hence complete. -/
theorem isClosed_sectorSet (S : Set ℕ) :
    IsClosed ((⨅ n ∈ Sᶜ, LinearMap.ker (lp.evalCLM ℂ (fun n : ℕ => sector d L n) 2 n).toLinearMap :
      Submodule ℂ (Fock d L)) : Set (Fock d L)) := by
  exact NYMomentum.isClosed_sectorSet S

instance (S : Set ℕ) : CompleteSpace (sectorSet d L S) := (isClosed_sectorSet S).completeSpace_coe

/-- The projection `1_{𝒩 ∈ S}` onto particle numbers in `S`. -/
def sectorProj (d : ℕ) (L : ℝ) [Fact (0 < L)] (S : Set ℕ) : Fock d L →L[ℂ] Fock d L :=
  (sectorSet d L S).starProjection

/-- The probability `Tr(Γ 1_{𝒩 ∈ S})` that the particle number is in `S`. -/
def DensityMatrix.prob (Γ : DensityMatrix d L) (S : Set ℕ) : ℝ :=
  (ContinuousLinearMap.trace (Γ.op ∘L sectorProj d L S)).re

/-- `u_p(x) = e^{ip·x}` on the centred cube, for every real `p`; not periodic in general. -/
def boxWave (L : ℝ) [Fact (0 < L)] (p : Space d) (x : Torus d L) : ℂ :=
  Complex.exp (Complex.I * (⟪p, rep x⟫_ℝ : ℝ))

/-- `‖ψ‖²_{a,n} = ∑_P (∑ⱼ e^{a|pⱼ|}) |ψ̂(P)|²` of (2.1), in `[0, ∞]`. -/
def expNormSq (a : ℝ) (ψ : L2 d L n) : ℝ≥0∞ :=
  ∑' K, ENNReal.ofReal ((∑ j, Real.exp (a * ‖momentum L (K j)‖)) * ‖coeff ψ K‖ ^ 2)

/-- `γ` is the one-particle density matrix, `⟪g, γf⟫ = Tr(Γ a(f)^* a(g))` (l. 386-388). -/
def IsOneParticle (Γ : DensityMatrix d L)
    (γ : Lp ℂ 2 (volume : Measure (Torus d L)) →L[ℂ] Lp ℂ 2 (volume : Measure (Torus d L))) : Prop :=
  ∀ f g, ⟪g, γ f⟫_ℂ =
    ContinuousLinearMap.trace (Γ.op ∘L (annihilation f).adjoint ∘L annihilation g)

/-- `Γ` is the pure state of the `n`-particle vector `ψ`. -/
def IsPure (Γ : DensityMatrix d L) (n : ℕ) (ψ : sector d L n) : Prop :=
  ∀ Ψ : Fock d L, Γ.op Ψ = ⟪ψ, Ψ n⟫_ℂ • lp.single 2 n ψ

/-- The function `x ↦ f(x - y)` on the torus, `f` being placed on the centred cube. -/
def Cc.box (f : Cc d) (L : ℝ) [Fact (0 < L)] (y x : Torus d L) : ℂ := f.1 (rep (x - y))

/-- The function `x ↦ W(x - z) f(x)`. -/
def Interaction.mulAt (W : Interaction d R) (z : Space d) (f : Cc d) : Cc d :=
  ⟨fun x => (W.toFun (x - z) : ℂ) * f.1 x,
    (Complex.continuous_ofReal.comp (W.continuous'.comp (continuous_id.sub continuous_const))).mul f.2.1,
    f.2.2.mul_left⟩

/-- The interaction of the two particles in the static equation, see (5.24); the field at `z` is
mollified at scale `η`. -/
def pairTerm (θ : Word d → ℂ) (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : Cc d) : ℂ :=
  ∫ z : Space d, conj (f₁.1 z) *
    θ [(true, g₁), (true, g₂), (false, W.mulAt z f₂), (false, φ.at η z)]

/-- The interaction of the two particles with a third one at `z` in the static equation, see (5.23);
mollified at scale `η`. -/
def thirdTerm (θ : Word d → ℂ) (W : Interaction d R) (φ : Mollifier d) (η : {η : ℝ // 0 < η})
    (f₁ f₂ g₁ g₂ : Cc d) : ℂ :=
  ∫ z : Space d,
    (θ [(true, φ.at η z), (true, g₁), (true, g₂), (false, f₂), (false, W.mulAt z f₁),
        (false, φ.at η z)] +
     θ [(true, φ.at η z), (true, g₁), (true, g₂), (false, W.mulAt z f₂), (false, f₁),
        (false, φ.at η z)])

/-- The equation `K + B + J = 0` of Remark 5.2 for all smooth test functions, with `B` and `J` as
limits `η → 0`. -/
def StaticEquation (θ : Word d → ℂ) (W : Interaction d R) (φ : Mollifier d) : Prop :=
  ∀ f₁ f₂ g₁ g₂ : CcSmooth d, Tendsto (fun η : {η : ℝ // 0 < η} => kinTerm θ f₁ f₂ g₁ g₂
      + (pairTerm θ W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc
          - conj (pairTerm θ W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc))
      + (thirdTerm θ W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc
          - conj (thirdTerm θ W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc)))
    (comap Subtype.val (𝓝 0)) (𝓝 0)

/-- Used in `letterOp`: the translated function on the torus is square integrable. -/
theorem Cc.memLp_box (f : Cc d) (L : ℝ) [Fact (0 < L)] (y : Torus d L) :
    MemLp (f.box L y) 2 (volume : Measure (Torus d L)) := by
  exact NYMomentum.Cc.memLp_box f L y

/-- The operator of a letter at the translation `y`: `(true, f)` gives `a(f)^*`, `(false, f)` gives
`a(f)`. -/
def letterOp (L : ℝ) [Fact (0 < L)] (y : Torus d L) (l : Bool × Cc d) : Fock d L →L[ℂ] Fock d L :=
  if l.1 then (annihilation (l.2.memLp_box L y).toLp).adjoint
  else annihilation (l.2.memLp_box L y).toLp

/-- The expectation of a product of smeared fields, averaged over all translations. -/
def DensityMatrix.avgWord {L : ℝ} [Fact (0 < L)] (Γ : DensityMatrix d L) (w : Word d) : ℂ :=
  ((L ^ d)⁻¹ : ℂ) * ∫ y : Torus d L,
    ContinuousLinearMap.trace (Γ.op ∘L (w.map (letterOp L y)).prod)

/-- The Gaussian moment `L^{-d} ∑_p e^{c|p|²} N_p(Γ)` of (1.8), in `[0, ∞]`. -/
def DensityMatrix.gaussian (Γ : DensityMatrix d L) (c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((L ^ d)⁻¹) *
    ∑' k : Mode d, ENNReal.ofReal (Real.exp (c * ‖momentum L k‖ ^ 2) * Γ.N k)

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

/-- Used in `sectorPropagator` (l. 211-213): `H_n` is self-adjoint. -/
theorem isSelfAdjoint_hamiltonianN (W : Interaction d R) (n : ℕ) :
    IsSelfAdjoint (hamiltonianN W L n) := by
  exact NYMomentum.isSelfAdjoint_hamiltonianN W.lib n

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

/-- Used in the homogeneous Gibbs states (l. 1950): `β(H_n - α·P_tot - μn)` is self-adjoint. -/
theorem isSelfAdjoint_homK (W : Interaction d R) (L : ℝ) [Fact (0 < L)] {β : ℝ} (hβ : 0 < β)
    (μ : ℝ) (α : Space d) (n : ℕ) : IsSelfAdjoint (homK W L β μ α n) := by
  exact NYMomentum.isSelfAdjoint_homK W.lib L hβ μ α n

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

/-- The unitary group `e^{-itH_n}` on the `n`-particle space. -/
def sectorPropagator (W : Interaction d R) (n : ℕ) (t : ℝ) : sector d L n →L[ℂ] sector d L n :=
  ((hamiltonianN W L n).spectralPVM (isSelfAdjoint_hamiltonianN W n)).integral
    (TauCeti.BoundedBorelFunction.expSymbol (-t))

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

/-- Used in `IsLocalGibbs` (l. 886-892): `K_n` is self-adjoint if `β ≥ β_* > 0`. -/
theorem isSelfAdjoint_localK {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) (n : ℕ) : IsSelfAdjoint (localK W m n) := by
  exact NYMomentum.isSelfAdjoint_localK hβ W.lib m.lib n

/-- The grand-canonical local Gibbs state (3.2) with multipliers `m`; its partition function is
finite. -/
abbrev IsLocalGibbs {βs L : ℝ} [Fact (0 < L)] (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) (Γ : DensityMatrix d L) : Prop :=
  IsGrandCanonical (localK W m) (isSelfAdjoint_localK hβ W m) Γ

/-- Section 1.1 (l. 250-256). Assumption I of Nachtergaele and Yau and `L > 2R` imply the standing
assumption (1.5): `W(0) ≥ W₀(0) > 0`. -/
theorem assumptionI_standing (W : Interaction 3 R) (hI : AssumptionI W) (hL : 2 * R < L) :
    (∀ D : Decomposition W, D.W₀ 0 ≤ W.toFun 0) ∧ 0 < W.toFun 0 ∧ Standing W L := by
  obtain ⟨h1, h2, h3⟩ := NYMomentum.assumptionI_standing W.lib hI.lib hL
  exact ⟨fun D => h1 D.lib, h2, h3.dim, h3.ne_zero, h3.range⟩

/-- (1.9) (l. 244-248). `e^{a|p|} ≤ e^{a²/(4c)} e^{c|p|²}`. -/
theorem compare_weights {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (p : Space d) :
    Real.exp (a * ‖p‖) ≤ Real.exp (a ^ 2 / (4 * c)) * Real.exp (c * ‖p‖ ^ 2) := by
  exact NYMomentum.compare_weights ha hc p

/-- Section 1.1 (l. 203-204). If `L > 2R`, the periodization `W_L` agrees with `W` on the centred
cube. -/
theorem periodic_eq (W : Interaction d R) (hL : 2 * R < L) (x : Torus d L) :
    W.periodic L x = W.toFun (rep x) := by
  exact NYMomentum.periodic_eq W.lib hL x

/-- Corollary 1.2 (l. 284-292). For Assumption I, `L > 2R` and any grand-canonical state with a
self-adjoint, number-preserving exponent, the high-momentum bound (1.8) fails on `[0, T₀L]`, even
with constants depending on `L`. -/
theorem c_NY (W : Interaction 3 R) (hI : AssumptionI W) (hL : 2 * R < L)
    (A : SectorOps 3 L) (hA : ∀ n, IsSelfAdjoint (A n)) (Γ : DensityMatrix 3 L)
    (hΓ : IsGrandCanonical A hA Γ) {T₀ : ℝ} (hT : 0 < T₀) :
    ¬ ∃ c > 0, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 (T₀ * L), (Γ.evolve W t).gaussian c ≤ ENNReal.ofReal C := by
  exact NYMomentum.c_NY W.lib hI.lib hL A hA Γ.lib hΓ hT

/-- Corollary 1.2, last sentence of the proof (l. 305-307). For local Gibbs states, (1.8) already
fails at time zero. -/
theorem c_NY_local {βs : ℝ} (hβ : 0 < βs) (W : Interaction 3 R) (hI : AssumptionI W)
    (hL : 2 * R < L) (m : Multipliers 3 L βs) (Γ : DensityMatrix 3 L)
    (h : IsGrandCanonical (localK W m) (isSelfAdjoint_localK hβ W m) Γ) {c : ℝ} (hc : 0 < c) :
    Γ.gaussian c = ∞ := by
  exact NYMomentum.c_NY_local hβ W.lib hI.lib hL m.lib Γ.lib h hc

/-- Theorem 1.1(i) (l. 268-275). If there are at least two particles with positive probability, the
exponential moment `M_a(Γ(t))` has infinite integral over every time interval of positive length. -/
theorem main_i (W : Interaction d R) (hW : Standing W L) (Γ : DensityMatrix d L)
    (h2 : 0 < Γ.prob {n | 2 ≤ n}) {a : ℝ} (ha : 0 < a) {s t : ℝ} (hst : s < t) :
    ∫⁻ τ in Set.Icc s t, (Γ.evolve W τ).M a = ∞ := by
  exact NYMomentum.main_i W.lib hW.lib Γ.lib h2 ha hst

/-- Theorem 1.1(i), stationary states (l. 276-277). A stationary state with the same property has
`M_a(Γ) = ∞` for every `a > 0`. -/
theorem main_i_stationary (W : Interaction d R) (hW : Standing W L) (Γ : DensityMatrix d L)
    (hs : ∀ t, Γ.evolve W t = Γ) (h2 : 0 < Γ.prob {n | 2 ≤ n}) {a : ℝ} (ha : 0 < a) :
    Γ.M a = ∞ := by
  exact NYMomentum.main_i_stationary W.lib hW.lib Γ.lib (fun t => congrArg DensityMatrix.lib (hs t)) h2 ha

/-- Theorem 1.1(ii) (l. 278-281). Every grand-canonical local Gibbs state, and every canonical one
with at least two particles, has `M_a(Γ) = ∞` for every `a > 0`. -/
theorem main_ii {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (hW : Standing W L)
    (m : Multipliers d L βs) (Γ : DensityMatrix d L)
    (h : IsGrandCanonical (localK W m) (isSelfAdjoint_localK hβ W m) Γ ∨
      ∃ N ≥ 2, IsCanonical (localK W m) (isSelfAdjoint_localK hβ W m) N Γ)
    {a : ℝ} (ha : 0 < a) : Γ.M a = ∞ := by
  exact NYMomentum.main_ii hβ W.lib hW.lib m.lib Γ.lib h ha

/-- Theorem 1.3(i) (l. 343-349). Only finitely many times in a bounded interval have `M_a(t) ≤ K`;
at most countably many have a finite exponential moment. -/
theorem time_i (W : Interaction d R) (hW : Standing W L) (Γ : DensityMatrix d L)
    (h2 : 0 < Γ.prob {n | 2 ≤ n}) :
    (∀ a K : ℝ, 0 < a → 0 < K → ∀ s t : ℝ,
      ({τ | (Γ.evolve W τ).M a ≤ ENNReal.ofReal K} ∩ Set.Icc s t).Finite) ∧
    {τ | ∃ a > 0, (Γ.evolve W τ).M a < ∞}.Countable := by
  exact NYMomentum.time_i W.lib hW.lib Γ.lib h2

/-- Theorem 1.3(ii) (l. 350-359). Outside a set of times of Hausdorff dimension zero, `e^{bM} R_t(M)
→ ∞` for every `b > 0`. The same holds for the tail integrated over any set of times of positive
measure. -/
theorem time_ii (W : Interaction d R) (hW : Standing W L) (Γ : DensityMatrix d L)
    (h2 : 0 < Γ.prob {n | 2 ≤ n}) :
    (∃ E : Set ℝ, dimH E = 0 ∧ ∀ t ∉ E, ∀ b > 0,
      Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop (𝓝 ∞)) ∧
    (∀ A : Set ℝ, MeasurableSet A → 0 < volume A → ∀ b > 0,
      Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * ∫⁻ t in A, (Γ.evolve W t).tail M)
        atTop (𝓝 ∞)) := by
  exact NYMomentum.time_ii W.lib hW.lib Γ.lib h2

/-- Theorem 1.3(ii), stationary states (l. 362-364). For a stationary state, `e^{bM} R(M) → ∞` for
every `b > 0`. -/
theorem time_ii_stationary (W : Interaction d R) (hW : Standing W L) (Γ : DensityMatrix d L)
    (hs : ∀ t, Γ.evolve W t = Γ) (h2 : 0 < Γ.prob {n | 2 ≤ n}) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M : ℝ => ENNReal.ofReal (Real.exp (b * M)) * Γ.tail M) atTop (𝓝 ∞) := by
  exact NYMomentum.time_ii_stationary W.lib hW.lib Γ.lib (fun t => congrArg DensityMatrix.lib (hs t)) h2 hb

/-- Section 1.3 (l. 418-419). The Gaussian sum over `|p| ≤ K` is at most the full sum of (1.8). -/
theorem truncated_le_gaussian (Γ : DensityMatrix d L) (c K : ℝ) :
    ∫⁻ p in {p : Space d | ‖p‖ ≤ K}, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2)) ∂Γ.momentumMeasure ≤
      Γ.gaussian c := by
  exact NYMomentum.truncated_le_gaussian Γ.lib c K

/-- Remark 1.5 (l. 386-389). The one-particle density matrix exists, is unique, and satisfies `0 ≤ γ
≤ 1`. -/
theorem one_particle (Γ : DensityMatrix d L) :
    (∃! γ : Lp ℂ 2 (volume : Measure (Torus d L)) →L[ℂ] Lp ℂ 2 (volume : Measure (Torus d L)),
      IsOneParticle Γ γ) ∧
    ∀ γ : Lp ℂ 2 (volume : Measure (Torus d L)) →L[ℂ] Lp ℂ 2 (volume : Measure (Torus d L)),
      IsOneParticle Γ γ → γ.IsPositive ∧ (1 - γ).IsPositive := by
  exact NYMomentum.one_particle Γ.lib

/-- Remark 1.5 (l. 381-415). With the integral over all real momenta, the Gaussian moment is
infinite for every state that has a particle with positive probability, also for the free gas. -/
theorem r_literal (hd : 1 ≤ d) (Γ : DensityMatrix d L) (h1 : 0 < Γ.prob {n | 1 ≤ n})
    (γ : Lp ℂ 2 (volume : Measure (Torus d L)) →L[ℂ] Lp ℂ 2 (volume : Measure (Torus d L)))
    (hγ : IsOneParticle Γ γ) (u : Space d → Lp ℂ 2 (volume : Measure (Torus d L)))
    (hu : ∀ p, (u p : Torus d L → ℂ) =ᵐ[volume] boxWave L p) {c : ℝ} (hc : 0 < c) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (c * ‖p‖ ^ 2) * (⟪u p, γ (u p)⟫_ℂ).re) = ∞ := by
  exact NYMomentum.r_literal hd Γ.lib h1 γ hγ u hu hc

/-- Remark 1.5, first display (l. 389-400). `(2π)^{-d} ∫ ⟨u_p, γu_p⟩ dp = Tr γ = Tr(Γ𝒩)`, as an
identity in `[0, ∞]`. -/
theorem r_literal_plancherel (Γ : DensityMatrix d L)
    (γ : Lp ℂ 2 (volume : Measure (Torus d L)) →L[ℂ] Lp ℂ 2 (volume : Measure (Torus d L)))
    (hγ : IsOneParticle Γ γ) (u : Space d → Lp ℂ 2 (volume : Measure (Torus d L)))
    (hu : ∀ p, (u p : Torus d L → ℂ) =ᵐ[volume] boxWave L p) :
    ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) * ∫⁻ p, ENNReal.ofReal (⟪u p, γ (u p)⟫_ℂ).re =
        γ.positiveTrace ∧
      γ.positiveTrace = ∑' k : Mode d, ENNReal.ofReal (Γ.N k) := by
  exact NYMomentum.r_literal_plancherel Γ.lib γ hγ u hu

/-- Remark 1.4, example (l. 366-379). The measure `∑_j e^{-r_j²} δ_{r_{j+1}}` has no exponential
moment, yet its tail beyond `r_j` is at most `2e^{-r_j²}`, which also beats the factor (1.12) along
`M = r_j`. -/
theorem r_sparse_example :
    (∀ a > 0, ∫⁻ r, ENNReal.ofReal (Real.exp (a * r)) ∂sparseMeasure =
        ∑' j, ENNReal.ofReal (Real.exp (a * sparseR j ^ 3 - sparseR j ^ 2)) ∧
      ∫⁻ r, ENNReal.ofReal (Real.exp (a * r)) ∂sparseMeasure = ∞) ∧
    (∀ j, sparseMeasure (Set.Ioi (sparseR j)) =
      ∑' k, ENNReal.ofReal (Real.exp (-sparseR (j + k) ^ 2))) ∧
    (∀ j, sparseMeasure (Set.Ioi (sparseR j)) ≤ ENNReal.ofReal (2 * Real.exp (-sparseR j ^ 2))) ∧
    ∀ T₀ δ : ℝ, 0 < T₀ → 0 < δ → Tendsto (fun j => ENNReal.ofReal
      (δ⁻¹ * T₀ * sparseR j * Real.exp (δ⁻¹ * T₀ * sparseR j)) * sparseMeasure (Set.Ioi (sparseR j)))
      atTop (𝓝 0) := by
  have e : sparseR = NYMomentum.sparseR := by
    funext j
    induction j with
    | zero => rfl
    | succ j h => simp only [sparseR, NYMomentum.sparseR, h]
  have e' : sparseMeasure = NYMomentum.sparseMeasure := by simp only [sparseMeasure, NYMomentum.sparseMeasure, e]
  rw [e, e']
  exact NYMomentum.r_sparse_example

/-- Remark 1.4 and the end of Section 4 (l. 366-369, 1325-1344). There is a state of `n ≥ 2`
particles for which the times where (1.14) fails for every `b` contain a dense `G_δ` set and are
uncountable. -/
theorem r_sparse_uncountable (hd : 1 ≤ d) (W : Interaction d R) (hn : 2 ≤ n) :
    ∃ (ψ : sector d L n) (Γ : DensityMatrix d L), ‖ψ‖ = 1 ∧ IsPure Γ n ψ ∧
      (∃ G : Set ℝ, IsGδ G ∧ Dense G ∧ (∀ q : ℚ, (q : ℝ) ∈ G) ∧
        (∀ t, t ∈ G ↔ ∃ᶠ m : ℕ in atTop,
          (Γ.evolve W t).tail m < ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2))) ∧
        ∀ t ∈ G, ∀ b > 0, liminf (fun M : ℝ =>
        ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop = 0) ∧
      ¬ {t : ℝ | ∀ b > 0, liminf (fun M : ℝ =>
        ENNReal.ofReal (Real.exp (b * M)) * (Γ.evolve W t).tail M) atTop = 0}.Countable := by
  obtain ⟨ψ, Γ, h⟩ := NYMomentum.r_sparse_uncountable hd W.lib hn (L := L)
  exact ⟨ψ, .ofLib Γ, h⟩

/-- Section 1.4 (l. 516-517). The Fourier transform of a smooth compactly supported potential has no
power law `|k|^{-l}` at infinity, not even as a lower bound. -/
theorem no_power_law (hd : 1 ≤ d) (W : Interaction d R)
    (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W.toFun) :
    ¬ ∃ A > 0, ∃ l : ℝ, ∀ᶠ k : Space d in Filter.cocompact (Space d), A ≤ ‖k‖ ^ l *
      ‖∫ x, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℝ)) * (W.toFun x : ℂ)‖ := by
  exact NYMomentum.no_power_law hd W.lib hW

/-- Section 1.4, after (1.21) (l. 538-549). If `n(p) = A|p|^{-4}|f̂(p)|²` for `|p| > P` with `A > 0`
and `f ≠ 0` in `L²` of bounded support, then `n` has no exponential moment. -/
theorem scattering_tail (f : Lp ℂ 2 (volume : Measure (Space 3))) (hf : f ≠ 0) {ρ : ℝ}
    (hs : ∀ᵐ x : Space 3, ρ < ‖x‖ → f x = 0) (ν : Space 3 → ℝ) {A P : ℝ}
    (hA : 0 < A)
    (h : ∀ p, P < ‖p‖ → ν p = A * ‖p‖⁻¹ ^ 4 * ‖∫ x, Complex.exp (-Complex.I * (⟪p, x⟫_ℝ : ℝ)) * f x‖ ^ 2)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ p in {p : Space 3 | P < ‖p‖}, ENNReal.ofReal (Real.exp (a * ‖p‖) * ν p) = ∞ := by
  exact NYMomentum.scattering_tail f hf hs ν hA h ha

/-- Section 1.4 (l. 553-555). A two-particle wave function is odd in the relative coordinate, and
its integral over every ball in that coordinate vanishes. -/
theorem two_particle_odd (ψ : sector d L 2) :
    (∀ᵐ X : Config d L 2,
      ((ψ : L2 d L 2) : Config d L 2 → ℂ) ![X 1, X 0] =
        -((ψ : L2 d L 2) : Config d L 2 → ℂ) X) ∧
    ∀ᵐ c : Torus d L,
      LocallyIntegrable (fun r : Space d => ((ψ : L2 d L 2) : Config d L 2 → ℂ) (rel L c r)) ∧
      (∀ᵐ r : Space d, ((ψ : L2 d L 2) : Config d L 2 → ℂ) (rel L c (-r)) =
        -((ψ : L2 d L 2) : Config d L 2 → ℂ) (rel L c r)) ∧
      ∀ ρ : ℝ, ∫ r in Metric.ball (0 : Space d) ρ,
        ((ψ : L2 d L 2) : Config d L 2 → ℂ) (rel L c r) = 0 := by
  exact NYMomentum.two_particle_odd ψ

/-- Sections 1.5 and 2 (l. 566-572, 683-695). No two-particle eigenfunction of `H` has a finite
exponential moment. -/
theorem two_particle_eigenfunction (W : Interaction d R) (hW : Standing W L) {a : ℝ} (ha : 0 < a)
    (E : ℝ) (ψ : sector d L 2) (h0 : ψ ≠ 0) (h : (ψ, (E : ℂ) • ψ) ∈ (hamiltonianN W L 2).graph) :
    expNormSq a (ψ : L2 d L 2) = ∞ := by
  exact NYMomentum.two_particle_eigenfunction W.lib hW.lib ha E ψ h0 h

/-- (2.1) (l. 644-651). `∑_p e^{a|p|} ⟨ψ, n_p ψ⟩ = ‖ψ‖²_{a,n}`. -/
theorem e_fourier {a : ℝ} (ha : 0 < a) (ψ : sector d L n) :
    ∑' k : Mode d, ENNReal.ofReal (Real.exp (a * ‖momentum L k‖) *
      (⟪(lp.single 2 n ψ : Fock d L), occupation L k (lp.single 2 n ψ)⟫_ℂ).re) =
      expNormSq a (ψ : L2 d L n) := by
  exact NYMomentum.e_fourier ha ψ

/-- (2.2) (l. 653-659). `L^d M_a(Γ)` is the sum of the contributions of all `n`-particle blocks, and
is at least `∑_k r_k ‖ψ_k‖²_{a,n}` for the eigenbasis of a block, zero eigenvalues omitted. -/
theorem e_positivity {a : ℝ} (ha : 0 < a) (Γ : DensityMatrix d L) :
    ENNReal.ofReal (L ^ d) * Γ.M a = ∑' m : ℕ, ∑' k : Mode d,
        ENNReal.ofReal (Real.exp (a * ‖momentum L k‖) * (ContinuousLinearMap.trace
          ((sectorProj d L {m} ∘L Γ.op ∘L sectorProj d L {m}) ∘L occupation L k)).re) ∧
    ∀ (n : ℕ) (ι : Type) (r : ι → ℝ) (v : ι → sector d L n), (∀ i, 0 < r i) → Orthonormal ℂ v →
      (∀ φ χ : sector d L n, HasSum (fun i => (r i : ℂ) * (⟪φ, v i⟫_ℂ * ⟪v i, χ⟫_ℂ))
        ⟪φ, Γ.op (lp.single 2 n χ) n⟫_ℂ) →
      ∑' i, ENNReal.ofReal (r i) * expNormSq a (v i : L2 d L n) ≤ ENNReal.ofReal (L ^ d) * Γ.M a := by
  exact NYMomentum.e_positivity ha Γ.lib

/-- Before (2.1) (l. 644-650). `n_p` acts on Fourier coefficients as multiplication by the number of
`j` with `pⱼ = p`. -/
theorem occupation_fourier (k : Mode d) (Ψ : Fock d L) (K : Fin n → Mode d) :
    coeff ((occupation L k Ψ) n : L2 d L n) K =
      (((Finset.univ.filter fun j => K j = k).card : ℕ) : ℂ) * coeff (Ψ n : L2 d L n) K := by
  exact NYMomentum.occupation_fourier k Ψ K

/-- Lemma 2.1 (l. 662-665). If `‖ψ‖_{a,n} < ∞`, then `ψ` has a jointly real analytic representative.
-/
theorem l_analytic (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (ψ : sector d L n)
    (h : ∑' K, ENNReal.ofReal ((∑ j, Real.exp (a * ‖momentum L (K j)‖)) *
      ‖coeff (ψ : L2 d L n) K‖ ^ 2) < ∞) :
    ∃ f : Config d L n → ℂ, IsAnalytic f ∧ ((ψ : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] f := by
  exact NYMomentum.l_analytic hn ha ψ h

/-- Lemma 2.2 (l. 711-719). If `D`, `F` are real analytic and `DU = F` as distributions, `U` being a
sum of one-body distributions and the weighted pair interactions, then `D = 0`. -/
theorem l_pair {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (hW : Standing W L) (hn : 2 ≤ n)
    (m : Multipliers d L βs) (q : Dist d L 1) (D F : Config d L n → ℂ)
    (hD : IsAnalytic D) (hF : IsAnalytic F)
    (h : ∀ φ (hφ : φ ∈ Test d L n),
      ∑ j, q.toFun ⟨marginal j (D * φ), marginal_mem j (mul_mem_test hD hφ)⟩
        + ∫ X, ((∑ i, ∑ j ∈ Finset.Ioi i, (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) : ℝ)
            : ℂ) * (D X * φ X) = ∫ X, F X * φ X) :
    D = 0 := by
  exact NYMomentum.l_pair hβ W.lib hW.lib hn m.lib q.lib D F hD hF h

/-- Section 2 (l. 681-698). A homogeneous grand-canonical Gibbs state, also with a constant momentum
multiplier `α`, has `M_a(Γ) = ∞` for every `a > 0`. -/
theorem homogeneous_infinite {L : ℝ} [Fact (0 < L)] (W : Interaction d R) (hW : Standing W L)
    {β : ℝ} (hβ : 0 < β) (μ : ℝ) (α : Space d) (Γ : DensityMatrix d L)
    (hΓ : IsGrandCanonical (homK W L β μ α) (isSelfAdjoint_homK W L hβ μ α) Γ) {a : ℝ}
    (ha : 0 < a) : Γ.M a = ∞ := by
  exact NYMomentum.homogeneous_infinite W.lib hW.lib hβ μ α Γ.lib hΓ ha

/-- Remark 2.3 (l. 805-813). For every time `t` and every `n` there is an `n`-particle state all of
whose exponential moments are finite at the time `t`. -/
theorem r_prescribe (hd : 1 ≤ d) (W : Interaction d R) (n : ℕ) (t : ℝ) :
    ∃ Γ : DensityMatrix d L, Γ.prob {n} = 1 ∧ ∀ a > 0, (Γ.evolve W t).M a < ∞ := by
  obtain ⟨Γ, h⟩ := NYMomentum.r_prescribe hd W.lib n t (L := L)
  exact ⟨.ofLib Γ, h⟩

/-- Section 3.1 (l. 860-864). `½ ∑_{i≠j} β(xᵢ) W_L(xᵢ - xⱼ) = ∑_{i<j} ½(β(xᵢ) + β(xⱼ)) W_L(xᵢ -
xⱼ)`. -/
theorem potential_symmetrized {βs : ℝ} (W : Interaction d R) (m : Multipliers d L βs)
    (X : Config d L n) :
    (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, m.β (X i) * W.periodic L (X i - X j) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) := by
  exact NYMomentum.potential_symmetrized W.lib m.lib X

/-- Section 3.1 (l. 865-867). Continuous multipliers on the unit torus with strictly positive
inverse temperature are admissible. -/
theorem continuous_multipliers (ζ : Torus d 1 → ℝ) (ξ : Torus d 1 → Space d) (β : Torus d 1 → ℝ)
    (hζ : Continuous ζ) (hξ : Continuous ξ) (hβ : Continuous β) (h : ∀ x, 0 < β x) :
    ∃ βs > 0, ∃ m : Multipliers d 1 βs, m.ζ = ζ ∧ m.ξ = ξ ∧ m.β = β := by
  obtain ⟨βs, h0, m, h⟩ := NYMomentum.continuous_multipliers ζ ξ β hζ hξ hβ h
  exact ⟨βs, h0, .ofLib m, h⟩

/-- Section 3.1 (l. 886). The form of `K_n` is closed. -/
theorem localForm_closed {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ)
    (ψ : ℕ → sector d L n) (Dψ : ℕ → Fin n → Fin d → L2 d L n)
    (h : ∀ k, IsMomentum (ψ k : L2 d L n) (Dψ k)) (φ : sector d L n) (hφ : Tendsto ψ atTop (𝓝 φ))
    (hC : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      (localForm W m ((ψ k - ψ l : sector d L n) : L2 d L n) ((ψ k - ψ l : sector d L n) : L2 d L n)
        (Dψ k - Dψ l) (Dψ k - Dψ l)).re < ε) :
    ∃ Dφ, IsMomentum (φ : L2 d L n) Dφ ∧
      Tendsto (fun k => (localForm W m ((ψ k - φ : sector d L n) : L2 d L n)
        ((ψ k - φ : sector d L n) : L2 d L n) (Dψ k - Dφ) (Dψ k - Dφ)).re) atTop (𝓝 0) := by
  exact NYMomentum.localForm_closed hβ W.lib m.lib n ψ Dψ h φ hφ hC

/-- Section 3.1 (l. 884-886). After a constant shift, the form norm is equivalent to the `H¹` norm.
-/
theorem localForm_equiv {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ c > 0, ∃ s C : ℝ, ∀ (ψ : sector d L n) (Dψ), IsMomentum (ψ : L2 d L n) Dψ →
      c * (‖ψ‖ ^ 2 + ∑ j, ∑ i, ‖Dψ j i‖ ^ 2) ≤
        (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) Dψ Dψ).re + s * ‖ψ‖ ^ 2 ∧
      (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) Dψ Dψ).re + s * ‖ψ‖ ^ 2 ≤
        C * (‖ψ‖ ^ 2 + ∑ j, ∑ i, ‖Dψ j i‖ ^ 2) := by
  exact NYMomentum.localForm_equiv hβ W.lib m.lib n

/-- Section 3.1 (l. 884-888). `K_n ≥ ½β_* T_n - C_n` in the sense of forms. -/
theorem localForm_lower {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ C : ℝ, ∀ (ψ : sector d L n) (Dψ), IsMomentum (ψ : L2 d L n) Dψ →
      βs / 2 * (∑ j, ∑ i, ‖Dψ j i‖ ^ 2 / 2) - C * ‖ψ‖ ^ 2 ≤
        (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) Dψ Dψ).re := by
  exact NYMomentum.localForm_lower hβ W.lib m.lib n

/-- Section 3.1 (l. 892). For `W ≥ 0`, the constant is linear in the particle number, `C_n = Cn`. -/
theorem localForm_lower_nonneg {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R)
    (h0 : ∀ x, 0 ≤ W.toFun x) (m : Multipliers d L βs) :
    ∃ C : ℝ, ∀ (n : ℕ) (ψ : sector d L n) (Dψ), IsMomentum (ψ : L2 d L n) Dψ →
      βs / 2 * (∑ j, ∑ i, ‖Dψ j i‖ ^ 2 / 2) - C * n * ‖ψ‖ ^ 2 ≤
        (localForm W m (ψ : L2 d L n) (ψ : L2 d L n) Dψ Dψ).re := by
  exact NYMomentum.localForm_lower_nonneg hβ W.lib h0 m.lib

/-- Section 3.1 (l. 888). `K_n` has compact resolvent. -/
theorem compactResolvent_localK {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) (n : ℕ) : (localK W m n).HasCompactResolvent := by
  exact NYMomentum.compactResolvent_localK hβ W.lib m.lib n

/-- Section 3.1 (l. 889-893). `0 < Tr_n e^{-K_n} < ∞`. -/
theorem trace_localK {βs : ℝ} (hd : 1 ≤ d) (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) (n : ℕ) :
    ∃ B : sector d L n →L[ℂ] sector d L n, IsNegExp _ (isSelfAdjoint_localK hβ W m n) B ∧
      0 < B.positiveTrace ∧ B.positiveTrace < ∞ := by
  exact NYMomentum.trace_localK hd hβ W.lib m.lib n

/-- Section 3.1 (l. 889-891). `Tr_n e^{-K_n} ≤ e^{C_n} Tr_n e^{-β_*T_n/2} < ∞`. -/
theorem trace_localK_le {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R) (m : Multipliers d L βs) (n : ℕ) :
    ∃ C : ℝ, ∀ B B₀ : sector d L n →L[ℂ] sector d L n,
      IsNegExp _ (isSelfAdjoint_localK hβ W m n) B →
      IsNegExp (homK (freeInteraction d) L (βs / 2) 0 0 n)
        (isSelfAdjoint_homK (freeInteraction d) L (half_pos hβ) 0 0 n) B₀ →
      B.positiveTrace ≤ ENNReal.ofReal (Real.exp C) * B₀.positiveTrace ∧ B₀.positiveTrace < ∞ := by
  exact NYMomentum.trace_localK_le hβ W.lib m.lib n

/-- Section 3.1 (l. 895-898). The weak equation for `K_n` holds against all test functions, not only
the antisymmetric ones. -/
theorem weak_equation_all_tests {βs : ℝ} (hβ : 0 < βs) (W : Interaction d R)
    (m : Multipliers d L βs) (ψ g : sector d L n) (h : (ψ, g) ∈ (localK W m n).graph)
    (Dψ) (hD : IsMomentum (ψ : L2 d L n) Dψ) (χ : L2 d L n) (Dχ) (hχ : IsMomentum χ Dχ) :
    localForm W m χ (ψ : L2 d L n) Dχ Dψ = ⟪χ, (g : L2 d L n)⟫_ℂ := by
  exact NYMomentum.weak_equation_all_tests hβ W.lib m.lib ψ g h Dψ hD χ Dχ hχ

/-- Lemma 3.1 (l. 909-914). For an orthonormal basis of real analytic functions, some `m = n + nd +
1` of the rows (3.8) have a determinant that is not identically zero. -/
theorem l_jets (hd : 1 ≤ d) (hn : 1 ≤ n) (φ : HilbertBasis ℕ ℂ (sector d L n))
    (f : ℕ → Config d L n → ℂ) (hf : ∀ k, IsAnalytic (f k))
    (hφ : ∀ k, ((φ k : L2 d L n) : Config d L n → ℂ) =ᵐ[volume] f k) :
    ∃ k : Fin n ⊕ (Fin n × Fin d) ⊕ Unit → ℕ, ∃ x,
      (Matrix.of fun r c => jet (f (k r)) x c).det ≠ 0 := by
  exact NYMomentum.l_jets hd hn φ f hf hφ

/-- Section 3.1 (l. 892-893). For `W ≥ 0` the grand-canonical local Gibbs state exists. -/
theorem exists_localGibbs_of_nonneg {βs : ℝ} (hd : 1 ≤ d) (hβ : 0 < βs) (W : Interaction d R)
    (h0 : ∀ x, 0 ≤ W.toFun x) (m : Multipliers d L βs) : ∃ Γ, IsLocalGibbs hβ W m Γ := by
  obtain ⟨Γ, h⟩ := NYMomentum.exists_localGibbs_of_nonneg hd hβ W.lib h0 m.lib
  exact ⟨.ofLib Γ, h⟩

/-- Lemma 4.1 (l. 1010-1022). Exponential smallness on a ball spreads to a larger ball with half the
rate. The gain `δ` depends only on the centre, the rate, the tube, the growth bounds and the range
of radii. -/
theorem lem_spread {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) {c τ r₀ r₁ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hr₀ : 0 < r₀) (G : Set (EuclideanSpace ℂ (Fin D)) → ℝ) :
    ∃ δ > 0, ∀ (ι : Type) (M : ι → ℝ) (B : ι → EuclideanSpace ℂ (Fin D) → ℂ), (∀ i, 0 ≤ M i) →
      (∀ i, ExpGrowth τ G (M i) (B i)) → ∀ r ∈ Set.Icc r₀ r₁, ∀ C : ℝ,
      (∀ i, ∀ y ∈ Metric.ball x r, ‖B i (realPt y)‖ ≤ C * Real.exp (-c * M i)) →
      ∃ C' > 0, ∀ i, ∀ y ∈ Metric.ball x (r + δ),
        ‖B i (realPt y)‖ ≤ C' * Real.exp (-(c / 2) * M i) := by
  obtain ⟨δ, h0, h⟩ := NYMomentum.lem_spread x hc hτ hr₀ G
  exact ⟨δ, h0, fun ι M B hM hB => h ι M B hM fun i => (hB i).lib⟩

/-- Corollary 4.2, `0 < p < ∞` (l. 1055-1066). If holomorphic functions with exponential growth
converge exponentially fast in `L^p` on compact sets, with polynomially bounded gradients, then a
limit that vanishes on a ball vanishes everywhere. -/
theorem cor_unique {D : ℕ} {τ : ℝ} (hτ : 0 < τ) (G : Set (EuclideanSpace ℂ (Fin D)) → ℝ)
    (M : ℕ → ℝ) (hM : Tendsto M atTop atTop) (B : ℕ → EuclideanSpace ℂ (Fin D) → ℂ)
    (hB : ∀ i, ExpGrowth τ G (M i) (B i)) (f : EuclideanSpace ℝ (Fin D) → ℂ)
    (hf : AEStronglyMeasurable f volume) {p : ℝ≥0∞} (hp : 0 < p) (hp' : p < ∞)
    (hLp : ∀ K, IsCompact K → ∃ C c : ℝ, 0 < c ∧ ∀ i,
      eLpNorm (fun y => B i (realPt y) - f y) p (volume.restrict K) ≤
        ENNReal.ofReal (C * Real.exp (-c * M i)))
    (hgrad : ∀ K, IsCompact K → ∃ C : ℝ, ∀ i, ∀ y ∈ K,
      ‖fderiv ℝ (fun y => B i (realPt y)) y‖ ≤ C * (1 + M i) ^ C)
    (x : EuclideanSpace ℝ (Fin D)) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ᵐ y ∂volume.restrict (Metric.ball x r), f y = 0) : f =ᵐ[volume] 0 := by
  exact NYMomentum.cor_unique hτ G M hM B (fun i => (hB i).lib) f hf hp hp' hLp hgrad x hr h0

/-- Corollary 4.2, `p = ∞` (l. 1055-1066). The same for uniform convergence to a continuous limit,
without a bound on the gradients. -/
theorem cor_unique_sup {D : ℕ} {τ : ℝ} (hτ : 0 < τ) (G : Set (EuclideanSpace ℂ (Fin D)) → ℝ)
    (M : ℕ → ℝ) (hM : Tendsto M atTop atTop) (B : ℕ → EuclideanSpace ℂ (Fin D) → ℂ)
    (hB : ∀ i, ExpGrowth τ G (M i) (B i)) (f : EuclideanSpace ℝ (Fin D) → ℂ) (hf : Continuous f)
    (hsup : ∀ K, IsCompact K → ∃ C c : ℝ, 0 < c ∧ ∀ i, ∀ y ∈ K,
      ‖B i (realPt y) - f y‖ ≤ C * Real.exp (-c * M i))
    (x : EuclideanSpace ℝ (Fin D)) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ y ∈ Metric.ball x r, f y = 0) : f = 0 := by
  exact NYMomentum.cor_unique_sup hτ G M hM B (fun i => (hB i).lib) f hf hsup x hr h0

/-- Lemma 4.3 (l. 1106-1114). Along no sequence `M → ∞` can the norm of the part of `ψ_t` at momenta
above `M` be at most `e^{-cM}` at both of two times `t`, `t + h` with `e^{-cM/2} ≤ |h| ≤ e^{-ηcM}`.
-/
theorem lem_two (W : Interaction d R) (hW : Standing W L) (hn : 2 ≤ n) (ψ : sector d L n)
    (hψ : ‖ψ‖ = 1) (t : ℝ) {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ¬ ∃ M h : ℕ → ℝ, Tendsto M atTop atTop ∧ ∀ i,
      Real.exp (-c * M i / 2) ≤ |h i| ∧ |h i| ≤ Real.exp (-η * c * M i) ∧
      ∀ s ∈ ({t, t + h i} : Set ℝ),
        highMass (sectorPropagator W n s ψ : L2 d L n) (M i) ≤
          ENNReal.ofReal (Real.exp (-c * M i) ^ 2) := by
  exact NYMomentum.lem_two W.lib hW.lib hn ψ hψ t hc hη hη'

/-- Section 5 (l. 1389-1391). The time average of the derivative of a bounded function tends to zero
as the interval grows. -/
theorem averaged_derivative (f f' : ℕ → ℝ → ℂ) (t₀ τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (hf : ∀ j t, HasDerivAt (f j) (f' j t) t) (hf' : ∀ j, Continuous (f' j)) {C : ℝ}
    (hC : ∀ j t, ‖f j t‖ ≤ C) :
    Tendsto (fun j => ((τ j)⁻¹ : ℂ) * ∫ t in (t₀ j)..(t₀ j + τ j), f' j t) atTop (𝓝 0) := by
  exact NYMomentum.averaged_derivative f f' t₀ τ hτ hf hf' hC

/-- Section 5, after (5.1) (l. 1362-1364). The mass of the averaged measure (5.1) is the particle
number per unit volume at time zero. -/
theorem averagedMeasure_mass (Γ : DensityMatrix d L) (W : Interaction d R) (t₀ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : (Γ.averagedMeasure W t₀ τ) Set.univ = Γ.density := by
  exact NYMomentum.averagedMeasure_mass Γ.lib W.lib t₀ hτ

/-- Section 5, after (5.1) (l. 1362-1364). For a stationary state the time average can be omitted.
-/
theorem averagedMeasure_stationary (Γ : DensityMatrix d L) (W : Interaction d R)
    (hs : ∀ t, Γ.evolve W t = Γ) (t₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Γ.averagedMeasure W t₀ τ = Γ.momentumMeasure := by
  exact NYMomentum.averagedMeasure_stationary Γ.lib W.lib (fun t => congrArg DensityMatrix.lib (hs t)) t₀ hτ

/-- Theorem 5.1 (l. 1367-1384). If the measures (5.1) are tight with masses bounded above and below,
and the time intervals do not shrink to zero, then every weak limit has the tail (5.3) and no
exponential moment, and the truncated moments (5.4) diverge. -/
theorem t_large (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (hL : Tendsto Ls atTop atTop)
    (Γ : ∀ j, DensityMatrix d (Ls j)) (t₀ τ : ℕ → ℝ) (hτ : ∃ τ₀ > 0, ∀ᶠ j in atTop, τ₀ ≤ τ j)
    (h : TightDense fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) :
    LimitsBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) ∧
    CutBlowUp (fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) ∧
    ∀ (φ : ℕ → ℕ) (ν : Measure (Space d)), StrictMono φ → IsFiniteMeasure ν →
      (∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ (φ j)).averagedMeasure W (t₀ (φ j)) (τ (φ j)))
        atTop (𝓝 (∫ p, f p ∂ν))) →
      ∀ a > 0, ∫⁻ p, ENNReal.ofReal (Real.exp (a * ‖p‖)) ∂ν = ∞ := by
  exact NYMomentum.t_large Ls hd W.lib hW hL (fun j => (Γ j).lib) t₀ τ hτ h.lib

/-- Section 5 (l. 1386-1387). A uniform bound on the time average of the kinetic energy per unit
volume gives tightness. -/
theorem tight_of_kinetic (Γ : ∀ j, DensityMatrix d (Ls j)) (W : Interaction d R) (t₀ τ : ℕ → ℝ)
    (C : ℝ)
    (h : ∀ j, ∫⁻ p, ENNReal.ofReal (‖p‖ ^ 2 / 2) ∂(Γ j).averagedMeasure W (t₀ j) (τ j) ≤
      ENNReal.ofReal C) :
    IsTightMeasureSet (Set.range fun j => (Γ j).averagedMeasure W (t₀ j) (τ j)) := by
  exact NYMomentum.tight_of_kinetic Ls (fun j => (Γ j).lib) W.lib t₀ τ C h

/-- Section 5 (l. 1393-1415). The condition on the time intervals is needed: for filled Fermi balls
and intervals shorter than `1/L`, the measures are tight with a compactly supported limit, and (5.3)
and (5.4) fail. -/
theorem shrinking_interval (hd : 1 ≤ d) (W : Interaction d R) (hL : Tendsto Ls atTop atTop) {k : ℝ}
    (hk : 0 < k) :
    ∃ (Γ : ∀ j, DensityMatrix d (Ls j)) (τ : ℕ → ℝ),
      (∀ j q, (Γ j).N q = if ‖momentum (Ls j) q‖ ≤ k then 1 else 0) ∧
      (∀ j, 0 < τ j ∧ τ j ≤ (Ls j)⁻¹) ∧
      TightDense (fun j => (Γ j).averagedMeasure W 0 (τ j)) ∧
      (∀ f : Space d →ᵇ ℝ, Tendsto (fun j => ∫ p, f p ∂(Γ j).averagedMeasure W 0 (τ j)) atTop
        (𝓝 (((2 * Real.pi) ^ d)⁻¹ * ∫ p in {p : Space d | ‖p‖ ≤ k}, f p))) ∧
      ¬ LimitsBlowUp (fun j => (Γ j).averagedMeasure W 0 (τ j)) ∧
      (∀ a > 0, limsup (fun j => ∫⁻ p in {p | ‖p‖ ≤ √(Real.log (Ls j))},
        ENNReal.ofReal (Real.exp (a * ‖p‖)) ∂(Γ j).averagedMeasure W 0 (τ j)) atTop < ∞) ∧
      ¬ CutBlowUp (fun j => (Γ j).averagedMeasure W 0 (τ j)) := by
  obtain ⟨Γ, τ, h1, h2, h3, h4⟩ := NYMomentum.shrinking_interval Ls hd W.lib hL hk
  exact ⟨fun j => .ofLib (Γ j), τ, h1, h2, ⟨h3.tight, h3.lower, h3.upper⟩, h4⟩

/-- Remark 5.2 (l. 1906-1914). The conclusions of Theorem 5.1 hold for states at a single time, if
every limit state satisfies the static equation `K + B + J = 0`. -/
theorem r_static (hd : 1 ≤ d) (W : Interaction d R) (hW : W.toFun ≠ 0) (Ls : ℕ → ℝ)
    [∀ j, Fact (0 < Ls j)] (hL : Tendsto Ls atTop atTop) (Γ : ∀ j, DensityMatrix d (Ls j))
    (h : TightDense fun j => (Γ j).momentumMeasure) (φ : Mollifier d)
    (hlim : ∀ (s : ℕ → ℕ) (θ : Word d → ℂ), StrictMono s →
      (∀ w, Tendsto (fun j => (Γ (s j)).avgWord w) atTop (𝓝 (θ w))) → StaticEquation θ W φ) :
    LimitsBlowUp (fun j => (Γ j).momentumMeasure) ∧ CutBlowUp (fun j => (Γ j).momentumMeasure) := by
  exact NYMomentum.r_static hd W.lib hW Ls hL (fun j => (Γ j).lib) h.lib φ.lib hlim

end NYMomentumComparator

end
