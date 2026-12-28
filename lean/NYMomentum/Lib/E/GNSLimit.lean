module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Limits of states on a sequence of C⋆-algebras

Let `ω j` be states on C⋆-algebras `𝔄 j`, and let `F j` be antilinear maps of a normed space into
`𝔄 j` which are bounded by one and satisfy the canonical anticommutation relations in the limit. The
limit of the states along an ultrafilter, represented by the Gelfand-Naimark-Segal construction on
the bounded sequences, gives bounded operators satisfying the relations exactly.
-/

open Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate ComplexOrder

@[expose] public noncomputable section

namespace NYMomentum.E

variable {𝔄 : ℕ → Type} [∀ j, CStarAlgebra (𝔄 j)] [∀ j, Nontrivial (𝔄 j)]

/-- Bounded sequences form a C⋆-algebra. -/
local instance : CStarAlgebra (lp 𝔄 ∞) where

local instance : PartialOrder (lp 𝔄 ∞) := CStarAlgebra.spectralOrder _
local instance : StarOrderedRing (lp 𝔄 ∞) := CStarAlgebra.spectralOrderedRing _

/-- A bounded sequence of complex numbers converges along an ultrafilter. -/
theorem exists_tendsto_of_bounded (U : Ultrafilter ℕ) {z : ℕ → ℂ} {C : ℝ} (hz : ∀ j, ‖z j‖ ≤ C) :
    ∃ w, Tendsto z U (𝓝 w) := by
  have hc : IsCompact (Metric.closedBall (0 : ℂ) C) := isCompact_closedBall 0 C
  obtain ⟨w, -, hw⟩ := hc.ultrafilter_le_nhds (U.map z) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact Eventually.of_forall fun j => by simpa using hz j)
  exact ⟨w, hw⟩

variable (U : Ultrafilter ℕ) (ω : ∀ j, 𝔄 j →ₗ[ℂ] ℂ) (hb : ∀ j x, ‖ω j x‖ ≤ ‖x‖)

/-- The limit functional on bounded sequences. -/
def limF (x : lp 𝔄 ∞) : ℂ := limUnder (U : Filter ℕ) fun j => ω j (x j)

omit [∀ j, Nontrivial (𝔄 j)] in
include hb in
/-- The limit functional is a limit. -/
theorem tendsto_limF (x : lp 𝔄 ∞) : Tendsto (fun j => ω j (x j)) U (𝓝 (limF U ω x)) :=
  tendsto_nhds_limUnder (exists_tendsto_of_bounded U fun j =>
    (hb j _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero x j))

/-- The limit functional is a positive linear functional. -/
def limP (hp : ∀ j x, 0 ≤ ω j (star x * x)) : lp 𝔄 ∞ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := limF U ω
      map_add' := fun x y => tendsto_nhds_unique (tendsto_limF U ω hb (x + y)) (by
        have h := (tendsto_limF U ω hb x).add (tendsto_limF U ω hb y)
        refine h.congr fun j => ?_
        rw [FunLike.coe_add, Pi.add_apply, map_add])
      map_smul' := fun c x => tendsto_nhds_unique (tendsto_limF U ω hb (c • x)) (by
        have h := (tendsto_limF U ω hb x).const_mul c
        refine h.congr fun j => ?_
        rw [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul]) }
    fun x hx => by
      obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
      refine ge_of_tendsto (tendsto_limF U ω hb (star y * y)) (Eventually.of_forall fun j => ?_)
      exact hp j (y j)

/-- The limit functional applied. -/
theorem limP_apply (hp : ∀ j x, 0 ≤ ω j (star x * x)) (x : lp 𝔄 ∞) :
    limP U ω hb hp x = limF U ω x := rfl

/-- Scalar sequences converging along the ultrafilter act as their limit. -/
theorem gns_scalar (hp : ∀ j x, 0 ≤ ω j (star x * x)) {x : lp 𝔄 ∞} {c : ℕ → ℂ} {c₀ : ℂ}
    (hx : ∀ j, x j = c j • 1) (hc : Tendsto c U (𝓝 c₀)) :
    (limP U ω hb hp).gnsStarAlgHom x = c₀ • ContinuousLinearMap.id ℂ _ := by
  set P := limP U ω hb hp with hP
  ext v
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (P.gnsStarAlgHom x).continuous
      (c₀ • ContinuousLinearMap.id ℂ P.GNS).continuous
  | ih b =>
    have h1 : P.gnsStarAlgHom x (b : P.GNS) =
        ((P.toPreGNS (x * P.ofPreGNS b) : P.PreGNS) : P.GNS) :=
      P.gnsNonUnitalStarAlgHom_apply_coe
    have h2 : (c₀ • ContinuousLinearMap.id ℂ P.GNS) (b : P.GNS) =
        ((P.toPreGNS (c₀ • P.ofPreGNS b) : P.PreGNS) : P.GNS) := by
      rw [map_smul, UniformSpace.Completion.coe_smul]; rfl
    rw [h1, h2, ← sub_eq_zero, ← UniformSpace.Completion.coe_sub, ← map_sub, ← norm_eq_zero,
      UniformSpace.Completion.norm_coe, P.preGNS_norm_def, P.ofPreGNS_toPreGNS]
    set y : lp 𝔄 ∞ := P.ofPreGNS b
    set z : lp 𝔄 ∞ := x * y - c₀ • y with hz
    have hzj : ∀ j, z j = (c j - c₀) • y j := fun j => by
      change (x * y) j - (c₀ • y) j = _
      change x j * y j - c₀ • y j = _
      rw [hx j, smul_mul_assoc, one_mul, sub_smul]
    have hlim : Tendsto (fun j => ω j ((star z * z) j)) U (𝓝 0) := by
      have h0 : Tendsto (fun j => ‖c j - c₀‖ ^ 2 * ‖y‖ ^ 2) U (𝓝 0) := by
        have h3 : Tendsto (fun j => c j - c₀) U (𝓝 0) := by simpa using hc.sub_const c₀
        simpa using (h3.norm.pow 2).mul_const (‖y‖ ^ 2)
      refine squeeze_zero_norm (fun j => ?_) h0
      refine (hb j _).trans ?_
      change ‖star (z j) * z j‖ ≤ _
      rw [CStarRing.norm_star_mul_self, hzj, norm_smul, ← mul_pow, ← sq]
      gcongr
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero y j
    have h4 : P (star z * z) = 0 := tendsto_nhds_unique (tendsto_limF U ω hb (star z * z)) hlim
    rw [h4]; simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The letters built from the fields. -/
def lettAlg {A : Type*} [Star A] (F : E → A) (l : Bool × E) : A :=
  if l.1 then star (F l.2) else F l.2

/-- **Limits of states with approximate anticommutation relations.** -/
theorem exists_gns_limit (h1 : ∀ j, ω j 1 = 1)
    (hp : ∀ j x, 0 ≤ ω j (star x * x)) (hb : ∀ j x, ‖ω j x‖ ≤ ‖x‖)
    (F : ∀ j, E → 𝔄 j) (hFa : ∀ j f g, F j (f + g) = F j f + F j g)
    (hFs : ∀ j (c : ℂ) f, F j (c • f) = conj c • F j f) (hFn : ∀ j f, ‖F j f‖ ≤ ‖f‖)
    (c : ℕ → E → E → ℂ) (hcar : ∀ j f g, F j f * star (F j g) + star (F j g) * F j f = c j f g • 1)
    (hc : ∀ f g, Tendsto (fun j => c j f g) U (𝓝 ⟪f, g⟫_ℂ))
    (hcar0 : ∀ j f g, F j f * F j g + F j g * F j f = 0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (Ω : H) (a : E →ₗ⋆[ℂ] (H →L[ℂ] H)), ‖Ω‖ = 1 ∧
      (∀ f g, a f ∘L (a g).adjoint + (a g).adjoint ∘L a f =
        ⟪f, g⟫_ℂ • ContinuousLinearMap.id ℂ H) ∧
      (∀ f g, a f ∘L a g + a g ∘L a f = 0) ∧
      ∀ w : List (Bool × E), Tendsto (fun j => ω j (w.map (lettAlg (F j))).prod) U
        (𝓝 ⟪Ω, (w.map fun l => if l.1 then (a l.2).adjoint else a l.2).prod Ω⟫_ℂ) := by
  set P := limP U ω hb hp with hP
  have hS : ∀ f, Memℓp (fun j => F j f) ∞ := fun f =>
    memℓp_infty ⟨‖f‖, by rintro _ ⟨j, rfl⟩; exact hFn j f⟩
  set S : E → lp 𝔄 ∞ := fun f => ⟨fun j => F j f, hS f⟩ with hSd
  have hSa : ∀ f g, S (f + g) = S f + S g := fun f g => lp.ext (funext fun j => hFa j f g)
  have hSs : ∀ (c : ℂ) f, S (c • f) = conj c • S f := fun c f =>
    lp.ext (funext fun j => hFs j c f)
  let a : E →ₗ⋆[ℂ] (P.GNS →L[ℂ] P.GNS) :=
    { toFun := fun f => P.gnsStarAlgHom (S f)
      map_add' := fun f g => by rw [hSa, map_add]
      map_smul' := fun c f => by rw [hSs, map_smul] }
  have had : ∀ f, (a f).adjoint = P.gnsStarAlgHom (star (S f)) := fun f =>
    (map_star P.gnsStarAlgHom (S f)).symm
  let Ω : P.GNS := ((P.toPreGNS 1 : P.PreGNS) : P.GNS)
  refine ⟨P.GNS, inferInstance, inferInstance, inferInstance, Ω, a, ?_, ?_, ?_, ?_⟩
  · have h2 : P 1 = 1 := tendsto_nhds_unique (tendsto_limF U ω hb 1)
      (tendsto_const_nhds.congr fun j => (h1 j).symm)
    rw [UniformSpace.Completion.norm_coe, P.preGNS_norm_def, P.ofPreGNS_toPreGNS, star_one, mul_one,
      h2]
    simp
  · intro f g
    rw [had]
    change P.gnsStarAlgHom (S f) * P.gnsStarAlgHom (star (S g)) +
      P.gnsStarAlgHom (star (S g)) * P.gnsStarAlgHom (S f) = _
    rw [← map_mul, ← map_mul, ← map_add]
    exact gns_scalar U ω hb hp (fun j => hcar j f g) (hc f g)
  · intro f g
    change P.gnsStarAlgHom (S f) * P.gnsStarAlgHom (S g) +
      P.gnsStarAlgHom (S g) * P.gnsStarAlgHom (S f) = _
    rw [← map_mul, ← map_mul, ← map_add]
    have : S f * S g + S g * S f = 0 := lp.ext (funext fun j => hcar0 j f g)
    rw [this, map_zero]
  · intro w
    set x : lp 𝔄 ∞ := (w.map (lettAlg S)).prod with hx
    have h3 : (w.map fun l => if l.1 then (a l.2).adjoint else a l.2).prod = P.gnsStarAlgHom x := by
      rw [hx, map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun l _ => ?_
      rcases l with ⟨b, f⟩
      cases b
      · rfl
      · exact had f
    have h4 : ∀ j, x j = (w.map (lettAlg (F j))).prod := by
      intro j
      rw [hx]
      clear h3 hx x
      induction w with
      | nil => rfl
      | cons l w ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih]
        rcases l with ⟨b, f⟩
        cases b <;> rfl
    have h5 : ⟪Ω, P.gnsStarAlgHom x Ω⟫_ℂ = P x := by
      have h6 : P.gnsStarAlgHom x Ω = ((P.toPreGNS (x * 1) : P.PreGNS) : P.GNS) :=
        P.gnsNonUnitalStarAlgHom_apply_coe
      rw [h6, UniformSpace.Completion.inner_coe, P.preGNS_inner_def]
      simp
    rw [h3, h5]
    exact (tendsto_limF U ω hb x).congr fun j => by rw [h4 j]

end NYMomentum.E

end
