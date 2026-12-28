module

public import NYMomentum.Defs.CutBlowUp
public import NYMomentum.Defs.TailBlowUp
public import NYMomentum.Defs.KinTerm
public import NYMomentum.Defs.PairTerm
public import NYMomentum.Defs.ThirdTerm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Interface between the two halves of the proof of `t_large`

These definitions are not statements of the paper. The first half (tex 1417-1719) constructs a term of
`LimitData W φ ν` for every weak limit `ν ≠ 0`; the second half (tex 1721-1887) derives `TailBlowUp ν` from it.
The same data with `ℓ = 0` serve `r_static`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.Shared

variable {d : ℕ} {R : ℝ}

/-- `f̂(p) = ∫ e^{-i p·x} f(x) dx`, the convention of the paper (1479). -/
def hat (f : Space d → ℂ) (p : Space d) : ℂ :=
  ∫ x, Complex.exp (-(Complex.I * ((⟪p, x⟫_ℝ : ℝ) : ℂ))) * f x

/-- one-particle space `L²(ℝ^d)` -/
abbrev OneP (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))

/-- a continuous function of compact support as an element of `L²(ℝ^d)` -/
def ccLp (f : Cc d) : OneP d := (f.2.1.memLp_of_hasCompactSupport f.2.2).toLp f.1

/-- A positive normalized state `θ` on words in the fields, represented on a Hilbert space (1498-1503), together with its two-point measure
`μ`: the anticommutation relations (e:car), the bound (e:pauli) and the two-point function (e:limtwo). -/
structure LimitState (θ : Word d → ℂ) (μ : Measure (Space d)) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  /-- the vector `Ω` -/
  Ω : H
  /-- the smeared field `a(f)`, antilinear in `f ∈ L²` -/
  a : OneP d →ₗ⋆[ℂ] (H →L[ℂ] H)
  norm_Ω : ‖Ω‖ = 1
  car : ∀ f g, a f ∘L (a g).adjoint + (a g).adjoint ∘L a f = ⟪f, g⟫_ℂ • ContinuousLinearMap.id ℂ H
  car_ann : ∀ f g, a f ∘L a g + a g ∘L a f = 0
  word : ∀ w : Word d, θ w =
    ⟪Ω, (w.map fun l => if l.1 then (a (ccLp l.2)).adjoint else a (ccLp l.2)).prod Ω⟫_ℂ
  pauli : μ ≤ ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume
  two_point : ∀ f g : Cc d, ⟪a (ccLp f) Ω, a (ccLp g) Ω⟫_ℂ = ∫ p, hat f.1 p * conj (hat g.1 p) ∂μ

attribute [instance] LimitState.normed LimitState.inner LimitState.complete

/-- Everything the exclusion argument uses about a limit measure `ν`: the three limit states `ω, ω⁺, ω⁻` with two-point measures dominated
by `C ν` (e:dom), and the equation (eq:weak) `K_ω + B_ω + J_ω = -i ℓ (c₊ 𝒢_{ω⁺} - c₋ 𝒢_{ω⁻})`, where the point evaluations in `B` and `J` are limits
of mollified fields, in the same form as in the definition `StaticEquation`. -/
structure LimitData (W : Interaction d R) (φ : Mollifier d) (ν : Measure (Space d)) where
  θ : Word d → ℂ
  θp : Word d → ℂ
  θm : Word d → ℂ
  μ : Measure (Space d)
  μp : Measure (Space d)
  μm : Measure (Space d)
  state : LimitState θ μ
  statep : LimitState θp μp
  statem : LimitState θm μm
  C : ℝ≥0∞
  C_ne_top : C ≠ ∞
  dom : μ ≤ C • ν
  domp : μp ≤ C • ν
  domm : μm ≤ C • ν
  /-- the particle density `ρ` of `ω` is positive -/
  pos : 0 < μ Set.univ
  ℓ : ℝ
  cp : ℝ
  cm : ℝ
  weak : ∀ f₁ f₂ g₁ g₂ : CcSmooth d, Tendsto (fun η : {η : ℝ // 0 < η} => kinTerm θ f₁ f₂ g₁ g₂
      + (pairTerm θ W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc
          - conj (pairTerm θ W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc))
      + (thirdTerm θ W φ η f₁.toCc f₂.toCc g₁.toCc g₂.toCc
          - conj (thirdTerm θ W φ η g₁.toCc g₂.toCc f₁.toCc f₂.toCc)))
    (comap Subtype.val (𝓝 0))
    (𝓝 (-(Complex.I * ℓ) * (cp * pairFn θp f₁.toCc f₂.toCc g₁.toCc g₂.toCc
      - cm * pairFn θm f₁.toCc f₂.toCc g₁.toCc g₂.toCc)))

end NYMomentum.Shared

end
