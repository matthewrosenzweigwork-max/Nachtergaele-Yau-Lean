module

public import NYMomentum.Lib.E.Forms
public import NYMomentum.Lib.E.TimeWeights
public import NYMomentum.Lib.G.TimeAverage
public import NYMomentum.Lib.H.Pure

/-!
# The averaged evolution equation in a sector

The triangular average of the commutator with the Hamiltonian is a difference of two uniform
averages of the pair function, for every vector of the sector.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

section Flow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- The derivative of `e^{-itA} z` for `z` in the domain. -/
theorem hasDerivAt_flow (hA : IsSelfAdjoint A) (z : A.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => G.flow hA s (z : H)) (-(G.flow hA t (Complex.I • A z))) t := by
  have h1 := (G.hasDerivAt_flow_neg hA z (-t)).scomp t (hasDerivAt_neg t)
  rw [neg_neg, neg_smul, one_smul] at h1
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply, neg_neg]

/-- The evolution preserves the domain and commutes with the operator. -/
theorem flow_mem_graph (hA : IsSelfAdjoint A) (z : A.domain) (t : ℝ) :
    (G.flow hA t (z : H), G.flow hA t (A z)) ∈ A.graph := by
  rw [hA.mem_graph_iff_forall_inner_eq]
  intro z'
  have h1 : HasDerivAt (fun s : ℝ => ⟪G.flow hA t (z : H), G.flow hA (-s) (z' : H)⟫_ℂ)
      ⟪G.flow hA t (z : H), G.flow hA (-0) (Complex.I • A z')⟫_ℂ 0 :=
    ((innerSL ℂ (G.flow hA t (z : H))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (G.hasDerivAt_flow_neg hA z' 0)
  have h2 : HasDerivAt (fun s : ℝ => ⟪G.flow hA s (z : H), G.flow hA (-t) (z' : H)⟫_ℂ)
      ⟪-(G.flow hA 0 (Complex.I • A z)), G.flow hA (-t) (z' : H)⟫_ℂ 0 := by
    have h := (hasDerivAt_flow hA z 0).inner ℂ (hasDerivAt_const (0 : ℝ) (G.flow hA (-t) (z' : H)))
    rwa [inner_zero_right, zero_add] at h
  have h3 : (fun s : ℝ => ⟪G.flow hA t (z : H), G.flow hA (-s) (z' : H)⟫_ℂ) =
      fun s : ℝ => ⟪G.flow hA s (z : H), G.flow hA (-t) (z' : H)⟫_ℂ := by
    funext s
    rw [← G.inner_flow, ← G.inner_flow, G.flow_comp, G.flow_comp, add_comm]
  rw [h3] at h1
  have h4 := h1.unique h2
  rw [neg_zero, G.flow_zero, G.flow_zero, inner_neg_left, inner_smul_right, inner_smul_left,
    Complex.conj_I, neg_mul, neg_neg, ← G.inner_flow] at h4
  exact (mul_left_cancel₀ Complex.I_ne_zero h4).symm

end Flow

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ} {m : ℕ}

/-- The expectation of the pair operator in the evolved vector. -/
def gF (W : Interaction d R) (f₁ f₂ g₁ g₂ : CcSmooth d) (ψ : sector d L (m + 2)) (t : ℝ) : ℂ :=
  ⟪(lp.single 2 (m + 2) (sectorPropagator W (m + 2) t ψ) : Fock d L),
    pOp L f₁.toCc f₂.toCc g₁.toCc g₂.toCc
      (lp.single 2 (m + 2) (sectorPropagator W (m + 2) t ψ))⟫_ℂ

/-- The derivative of the expectation of the pair operator, on the domain. -/
theorem hasDerivAt_gF (W : Interaction d R) (f₁ f₂ g₁ g₂ : CcSmooth d)
    (hs : ∀ f ∈ [f₁, f₂, g₁, g₂], Function.support f.toCc.1 ⊆ cube d L ∧
      Function.support f.lap.1 ⊆ cube d L)
    (ψ : (hamiltonianN W L (m + 2)).domain) (t : ℝ) :
    HasDerivAt (gF W f₁ f₂ g₁ g₂ (ψ : sector d L (m + 2)))
      (-Complex.I * bF W f₁ f₂ g₁ g₂ (sectorPropagator W (m + 2) t (ψ : sector d L (m + 2)))) t := by
  set hA := isSelfAdjoint_hamiltonianN (L := L) W (m + 2)
  set z : sector d L (m + 2) := sectorPropagator W (m + 2) t (ψ : sector d L (m + 2))
  set z' : sector d L (m + 2) := sectorPropagator W (m + 2) t (hamiltonianN W L (m + 2) ψ)
  have h1 : (z, z') ∈ (hamiltonianN W L (m + 2)).graph := flow_mem_graph hA ψ t
  unfold hamiltonianN at h1
  rw [A.graph_energyGraph] at h1
  have h2 : A.EnergyRel W (kinE L) 1 (z : L2 d L (m + 2)) (z' : L2 d L (m + 2)) := h1
  have h3 := comm_eq_bF W f₁ f₂ g₁ g₂ hs h2
  have h4 : HasDerivAt (fun s : ℝ => sectorPropagator W (m + 2) s (ψ : sector d L (m + 2)))
      (-(Complex.I • z')) t := by
    have h := hasDerivAt_flow hA ψ t
    rw [map_smul] at h
    exact h
  have h5 : HasDerivAt (fun s : ℝ => A.sectorIncl d L (m + 2)
      (sectorPropagator W (m + 2) s (ψ : sector d L (m + 2))))
      (A.sectorIncl d L (m + 2) (-(Complex.I • z'))) t :=
    ((A.sectorIncl d L (m + 2)).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t h4
  have h6 := h5.inner ℂ (((pOp L f₁.toCc f₂.toCc g₁.toCc g₂.toCc).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt t h5)
  refine h6.congr_deriv ?_
  rw [map_neg, map_smul]
  change ⟪A.sectorIncl d L (m + 2) z, pOp L f₁.toCc f₂.toCc g₁.toCc g₂.toCc
      (-(Complex.I • A.sectorIncl d L (m + 2) z'))⟫_ℂ +
    ⟪-(Complex.I • A.sectorIncl d L (m + 2) z'), pOp L f₁.toCc f₂.toCc g₁.toCc g₂.toCc
      (A.sectorIncl d L (m + 2) z)⟫_ℂ = _
  rw [map_neg, map_smul, inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left,
    Complex.conj_I, ← h3]
  simp only [A.sectorIncl_apply]
  ring

/-- **The averaged evolution equation**, for every vector of the sector. -/
theorem duhamel (W : Interaction d R) (f₁ f₂ g₁ g₂ : CcSmooth d)
    (hs : ∀ f ∈ [f₁, f₂, g₁, g₂], Function.support f.toCc.1 ⊆ cube d L ∧
      Function.support f.lap.1 ⊆ cube d L) (a : ℝ) {h : ℝ} (hh : 0 < h)
    (ψ : sector d L (m + 2)) :
    ∫ t, bF W f₁ f₂ g₁ g₂ (sectorPropagator W (m + 2) t ψ) ∂tent a h =
      Complex.I * (h : ℂ)⁻¹ * (∫ t, gF W f₁ f₂ g₁ g₂ ψ t ∂unif (a + h) h -
        ∫ t, gF W f₁ f₂ g₁ g₂ ψ t ∂unif a h) := by
  have i1 := isProbabilityMeasure_unif a hh
  have i2 := isProbabilityMeasure_unif (a + h) hh
  have i3 := isProbabilityMeasure_tent a hh
  obtain ⟨cb, K, hK, hb⟩ := bF_form W f₁ f₂ g₁ g₂ L m
  set P := pOp L f₁.toCc f₂.toCc g₁.toCc g₂.toCc
  have hinc : Continuous fun ψ : sector d L (m + 2) => (lp.single 2 (m + 2) ψ : Fock d L) :=
    (A.sectorIncl d L (m + 2)).continuous
  have cq : Continuous fun ψ : sector d L (m + 2) =>
      ⟪(lp.single 2 (m + 2) ψ : Fock d L), P (lp.single 2 (m + 2) ψ)⟫_ℂ :=
    hinc.inner (P.continuous.comp hinc)
  have bq : ∀ ψ : sector d L (m + 2), ‖⟪(lp.single 2 (m + 2) ψ : Fock d L),
      P (lp.single 2 (m + 2) ψ)⟫_ℂ‖ ≤ ‖P‖ * ‖ψ‖ ^ 2 := by
    intro ψ
    have hn : ‖(lp.single 2 (m + 2) ψ : Fock d L)‖ = ‖ψ‖ :=
      (A.sectorIncl d L (m + 2)).norm_map ψ
    calc _ ≤ ‖(lp.single 2 (m + 2) ψ : Fock d L)‖ * (‖P‖ * ‖(lp.single 2 (m + 2) ψ : Fock d L)‖) :=
          (norm_inner_le_norm _ _).trans (by gcongr; exact P.le_opNorm _)
      _ = _ := by rw [hn]; ring
  have avg : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (q : sector d L (m + 2) → ℂ) (K : ℝ), 0 ≤ K →
      Continuous q → (∀ ψ, ‖q ψ‖ ≤ K * ‖ψ‖ ^ 2) →
      Continuous fun ψ : sector d L (m + 2) => ∫ t, q (sectorPropagator W (m + 2) t ψ) ∂μ :=
    fun μ _ q K hK hq hb => continuous_avg_form μ hK
      (fun ψ => (hq.comp (H.continuous_sectorPropagator W ψ)).aestronglyMeasurable)
      (fun t => hq.comp (sectorPropagator W (m + 2) t).continuous)
      fun t ψ => (hb _).trans_eq (by rw [H.norm_sectorPropagator])
  have hd : Dense ((hamiltonianN W L (m + 2)).domain : Set (sector d L (m + 2))) :=
    (isSelfAdjoint_hamiltonianN (L := L) W (m + 2)).dense_domain
  have cl : Continuous fun ψ : sector d L (m + 2) =>
      ∫ t, bF W f₁ f₂ g₁ g₂ (sectorPropagator W (m + 2) t ψ) ∂tent a h :=
    avg (tent a h) (fun ψ => bF W f₁ f₂ g₁ g₂ ψ) K hK cb hb
  have cr : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], Continuous fun ψ : sector d L (m + 2) =>
      ∫ t, gF W f₁ f₂ g₁ g₂ ψ t ∂μ := fun μ _ => avg μ _ ‖P‖ (ContinuousLinearMap.opNorm_nonneg P) cq bq
  refine congrFun (cl.ext_on hd (continuous_const.mul ((cr (unif (a + h) h)).sub (cr (unif a h))))
    fun ψ hψ => ?_) ψ
  refine integral_tent a hh (cb.comp (H.continuous_sectorPropagator W ψ))
    (cq.comp (H.continuous_sectorPropagator W ψ))
    (fun t => hasDerivAt_gF W f₁ f₂ g₁ g₂ hs ⟨ψ, hψ⟩ t) (M := K * ‖ψ‖ ^ 2) fun t => ?_
  exact (hb _).trans_eq (by rw [H.norm_sectorPropagator])

end NYMomentum.E

end
