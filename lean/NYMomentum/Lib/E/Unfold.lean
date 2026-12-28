module

public import NYMomentum.Lib.E.CommLimit
public import NYMomentum.Lib.E.LimitField
public import NYMomentum.Lib.E.OpCont

/-!
# Integrals over the torus as integrals over `ℝ^d`

In a large box, the cut-off integrals over the torus are integrals over `ℝ^d` of expectations of
the operators `opPT`, with the position measured from the translation `y`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.E

open NYMomentum.B NYMomentum.Shared

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {R : ℝ}

/-- The class on the torus of a point of `ℝ^d`. -/
def cl (L : ℝ) (z : Space d) : Torus d L := fun i => ((z.ofLp i : ℝ) : AddCircle L)

omit [Fact (0 < L)] in
/-- The class map is continuous. -/
theorem continuous_cl : Continuous (cl L : Space d → Torus d L) := by
  unfold cl
  exact continuous_pi fun i => (AddCircle.continuous_mk' L).comp (PiLp.continuous_apply 2 _ i)

/-- The class of the representative. -/
theorem cl_rep (x : Torus d L) : cl L (rep x) = x := funext fun i => coe_rep x i

/-- The coordinates of a representative. -/
theorem abs_rep_le (x : Torus d L) (i : Fin d) : |(rep x).ofLp i| ≤ L / 2 := by
  have h := (AddCircle.equivIco L (-(L / 2)) (x i)).2
  rw [abs_le]
  change -(L / 2) ≤ ((AddCircle.equivIco L (-(L / 2)) (x i) : _) : ℝ) ∧ _
  exact ⟨h.1, by have := h.2; change ((AddCircle.equivIco L (-(L / 2)) (x i) : _) : ℝ) ≤ _; linarith⟩

/-- In a large box only one translate of the interaction contributes. -/
theorem periodic_sub_eq (W : Interaction d R) {r : ℝ} (hL : 2 * r < L)
    (u z : Torus d L) (hu : ‖rep u‖ ≤ r - |R|) :
    W.periodic L (u - z) = W.toFun (rep u - rep z) := by
  have e : u - z = fun i => (((rep u - rep z).ofLp i : ℝ) : AddCircle L) := by
    funext i
    rw [PiLp.sub_apply, AddCircle.coe_sub, coe_rep, coe_rep]
    rfl
  rw [e, A.periodic_coe, tsum_eq_single 0]
  · congr 1
    ext i
    simp
  · intro k hk
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    by_contra h
    have h1 := W.support' (subset_tsupport _ h)
    rw [mem_closedBall_zero_iff] at h1
    have h2 := (PiLp.norm_apply_le _ i).trans h1
    have h3 := (PiLp.norm_apply_le (rep u) i).trans hu
    have h4 := abs_rep_le z i
    have hL0 : 0 < L := Fact.out
    have h5 : L ≤ |L * (k i : ℝ)| := by
      rw [abs_mul, abs_of_pos hL0]
      have h6 : (1 : ℝ) ≤ |(k i : ℝ)| := by
        exact_mod_cast Int.one_le_abs (by simpa using hi)
      nlinarith
    rw [Real.norm_eq_abs] at h2 h3
    have h7 : (WithLp.toLp 2 (rep u - rep z).ofLp + WithLp.toLp 2 fun i => L * (k i : ℝ)).ofLp i =
        (rep u).ofLp i - (rep z).ofLp i + L * (k i : ℝ) := rfl
    rw [h7] at h2
    have h8 := le_abs_self R
    rw [abs_le] at h2 h3 h4
    rcases abs_cases (L * (k i : ℝ)) with ⟨h9, -⟩ | ⟨h9, -⟩ <;> rw [h9] at h5 <;> linarith

/-- The periodized interaction acts on a boxed function like the interaction. -/
theorem wz_box (W : Interaction d R) {r : ℝ} (hL : 2 * r < L) {f : Cc d}
    (hf : ∀ x, r - |R| ≤ ‖x‖ → f.1 x = 0) (z y : Torus d L) :
    wz W (z + y) (trn y (resLp d L (ccLp f))) =
      trn y (resLp d L (ccLp (W.mulAt (rep z) f))) := by
  have hq := (measurePreserving_sub_right (volume : Measure (Torus d L)) y).quasiMeasurePreserving
  have h0 : ∀ g : Cc d, ∀ᵐ x : Torus d L, trn y (resLp d L (ccLp g)) x = g.1 (rep (x - y)) := by
    intro g
    have h1 : ∀ᵐ x : Torus d L, ccLp g (rep x) = g.1 (rep x) :=
      (measurePreserving_rep (d := d) (L := L)).quasiMeasurePreserving.ae
        (ae_restrict_of_ae (s := cube d L) (ccLp_ae g))
    filter_upwards [trn_ae y (resLp d L (ccLp g)), hq.ae (h1.and (resLp_ae (L := L) (ccLp g)))]
      with x hx hx'
    rw [hx, hx'.2, hx'.1]
  refine Lp.ext ?_
  filter_upwards [wz_ae W (z + y) (trn y (resLp d L (ccLp f))), h0 f, h0 (W.mulAt (rep z) f)]
    with x h1 h2 h3
  rw [h1, h2, h3]
  change _ = (W.toFun (rep (x - y) - rep z) : ℂ) * f.1 (rep (x - y))
  by_cases h : r - |R| ≤ ‖rep (x - y)‖
  · rw [hf _ h, mul_zero, mul_zero]
  · rw [show x - (z + y) = (x - y) - z by abel, periodic_sub_eq W hL _ _ (not_le.1 h).le]

/-- Translations of the cut-off point mass. -/
theorem trn_dl (S : Finset (Mode d)) (y z : Torus d L) : trn y (dl S z) = dl S (z + y) := by
  rw [dl, dl, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, trn_pw, smul_smul, planeWave1_eq_chr, planeWave1_eq_chr]
  congr 1
  have h : chr k (z + y) = chr k z * chr k y := by
    have h1 := chr_sub (L := L) k z (-y)
    rw [sub_neg_eq_add] at h1
    have h2 : conj (chr k (-y)) = chr k y := by
      have h3 := chr_sub (L := L) k 0 y
      rw [zero_sub] at h3
      have h4 : chr k (0 : Torus d L) = 1 := by simp [chr]
      rw [h3, h4, mul_one, Complex.conj_conj]
    rw [h1, h2, mul_comm]
  rw [h]
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-- `a(g₂) a(g₁)` commutes with a third annihilation operator. -/
theorem ann_GG (g₁ g₂ : Cc d) (y : Torus d L) (h : H1 d L) (Ψ : Fock d L) :
    annihilation h (GG L g₁ g₂ y Ψ) = GG L g₁ g₂ y (annihilation h Ψ) := by
  rw [GG, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, fld, fld, ann_swap h,
    ann_swap h, map_neg, neg_neg]

/-- Matrix elements of `opPT`. -/
theorem inner_opPT (W : Interaction d R) (f₁ f₂ g₁ g₂ : Cc d) (z : Space d) (y : Torus d L)
    (h : H1 d L) (Ψ : Fock d L) : ⟪Ψ, opPT L W f₁ f₂ g₁ g₂ z y h Ψ⟫_ℂ =
      conj (f₁.1 z) * ⟪GG L g₁ g₂ y Ψ, fld L y (ccLp (W.mulAt z f₂)) (ah y h Ψ)⟫_ℂ +
      ⟪GG L g₁ g₂ y (ah y h Ψ), fld L y (ccLp f₂) (fld L y (ccLp (W.mulAt z f₁)) (ah y h Ψ)) +
        fld L y (ccLp (W.mulAt z f₂)) (fld L y (ccLp f₁) (ah y h Ψ))⟫_ℂ := by
  change ⟪Ψ, (GG L g₁ g₂ y).adjoint (Mp L W f₁ f₂ z y (ah y h Ψ)) +
    (GG L g₁ g₂ y ∘L ah y h).adjoint (Mt L W f₁ f₂ z y (ah y h Ψ))⟫_ℂ = _
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  congr 1
  exact inner_smul_right _ _ _

/-- **The cut-off integral over the torus is an integral over `ℝ^d`.** -/
theorem integral_torus_eq (W : Interaction d R) {f₁ f₂ : Cc d} (g₁ g₂ : Cc d) {r : ℝ}
    (hL : 2 * r < L)
    (hf : ∀ x, r - |R| ≤ ‖x‖ → f₁.1 x = 0 ∧ f₂.1 x = 0)
    (hz : ∀ z : Space d, r ≤ ‖z‖ → f₁.1 z = 0 ∧ (W.mulAt z f₁).1 = 0 ∧ (W.mulAt z f₂).1 = 0)
    (S : Finset (Mode d)) (y : Torus d L) (Ψ : Fock d L) :
    ∫ z, (pairI W S (trn y (resLp d L (ccLp f₁))) (trn y (resLp d L (ccLp f₂)))
        (GG L g₁ g₂ y Ψ) Ψ z +
      thirdI W S (trn y (resLp d L (ccLp f₁))) (trn y (resLp d L (ccLp f₂)))
        (GG L g₁ g₂ y Ψ) Ψ z) =
    ∫ z in Metric.closedBall (0 : Space d) r,
      ⟪Ψ, opPT L W f₁ f₂ g₁ g₂ z y (dl S (cl L z)) Ψ⟫_ℂ := by
  set F : Space d → ℂ := fun z => ⟪Ψ, opPT L W f₁ f₂ g₁ g₂ z y (dl S (cl L z)) Ψ⟫_ℂ with hF
  have hc : Continuous F := continuous_const.inner ((continuous_opPT W f₁ f₂ g₁ g₂ continuous_id
    continuous_const ((continuous_dl S).comp continuous_cl)).clm_apply continuous_const)
  have h0 : ∀ z, r ≤ ‖z‖ → F z = 0 := by
    intro z hz'
    simp only [hF]
    rw [opPT_eq_zero W g₁ g₂ (hz z hz')]
    simp
  have h1 : ∀ᵐ z : Torus d L, pairI W S (trn y (resLp d L (ccLp f₁)))
        (trn y (resLp d L (ccLp f₂))) (GG L g₁ g₂ y Ψ) Ψ (z + y) +
      thirdI W S (trn y (resLp d L (ccLp f₁))) (trn y (resLp d L (ccLp f₂)))
        (GG L g₁ g₂ y Ψ) Ψ (z + y) = F (rep z) := by
    have h2 : ∀ᵐ x : Torus d L, ccLp f₁ (rep x) = f₁.1 (rep x) :=
      (measurePreserving_rep (d := d) (L := L)).quasiMeasurePreserving.ae
        (ae_restrict_of_ae (s := cube d L) (ccLp_ae f₁))
    filter_upwards [h2, resLp_ae (L := L) (ccLp f₁), (measurePreserving_add_right
      (volume : Measure (Torus d L)) y).quasiMeasurePreserving.ae
        (trn_ae y (resLp d L (ccLp f₁)))] with z h2 h3 h4
    rw [add_sub_cancel_right] at h4
    simp only [hF]
    rw [pairI, thirdI, h4, h3, h2, wz_box W hL (fun x hx => (hf x hx).1),
      wz_box W hL (fun x hx => (hf x hx).2), cl_rep, ← trn_dl, ann_GG, inner_opPT]
    rfl
  rw [← integral_add_right_eq_self _ y, integral_congr_ae h1]
  have hm := measurePreserving_rep (d := d) (L := L)
  rw [show ∫ z : Torus d L, F (rep z) = ∫ z in cube d L, F z by
    rw [← hm.map_eq, integral_map hm.aemeasurable hc.aestronglyMeasurable]]
  have hs : Metric.closedBall (0 : Space d) r ⊆ cube d L := fun z hz' => mem_cube_of_norm_lt (by
    rw [mem_closedBall_zero_iff] at hz'; linarith)
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_cube d L) hs
    fun z hz' => h0 z ?_)
  have h5 := hz'.2
  rw [mem_closedBall_zero_iff, not_le] at h5
  exact h5.le

end NYMomentum.E

end
