module

public import NYMomentum.Lib.G.LPair

/-!
# Conclusion of `l:pair` (tex 741-760)

Four distant points give a zero of the right side of (e:rectangle), hence it vanishes; the
configuration (e:fourpoints) then forces the product of the four values of `D` to vanish.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace NYMomentum.G

variable {d : ℕ} {L : ℝ} {n N : ℕ} {R βs : ℝ}

/-- The four corner positions can be prescribed. -/
theorem exists_corners (hn : 2 ≤ n) (a b : Bool → Torus d L) :
    ∃ Y : Config d L (n + 2), (∀ i, Y (cx hn i) = a i) ∧ ∀ j, Y (cy hn j) = b j := by
  have h1 : ∀ i j, cx hn i ≠ cy hn j := fun i j h => by
    rw [← corner_zero hn i j, ← corner_one hn i j] at h
    have := corner_injective hn i j h
    simp [Fin.ext_iff] at this
  have h2 : cx hn false ≠ cx hn true := by simp [cx, corner, Fin.ext_iff]; omega
  have h3 : cy hn false ≠ cy hn true := by simp [cy, corner, Fin.ext_iff]; omega
  refine ⟨fun l => if l = cx hn false then a false else if l = cx hn true then a true
    else if l = cy hn false then b false else b true, ?_, ?_⟩
  · rintro (_ | _)
    · simp
    · simp [h2.symm]
  · rintro (_ | _)
    · simp [(h1 _ _).symm]
    · simp [(h1 _ _).symm, h3.symm]

variable [Fact (0 < L)]

/-- `l:pair`, the statement of the source. -/
theorem lPair (hβ : 0 < βs) (W : Interaction d R) (hW : Standing W L) (hn : 2 ≤ n)
    (m : Multipliers d L βs) (q : Dist d L 1) (D F : Config d L n → ℂ)
    (hD : IsAnalytic D) (hF : IsAnalytic F)
    (h : ∀ φ (hφ : φ ∈ Test d L n),
      ∑ j, q.toFun ⟨marginal j (D * φ), marginal_mem j (mul_mem_test hD hφ)⟩
        + ∫ X, ((∑ i, ∑ j ∈ Finset.Ioi i, (m.β (X i) + m.β (X j)) / 2 * W.periodic L (X i - X j) : ℝ)
            : ℂ) * (D X * φ X) = ∫ X, F X * φ X) :
    D = 0 := by
  let A : Bool → Bool → Config d L (n + 2) → ℂ := fun i j Y => D (Y ∘ corner hn i j)
  let B : Bool → Bool → Config d L (n + 2) → ℂ := fun i j Y => F (Y ∘ corner hn i j)
  let cof : Bool → Bool → Config d L (n + 2) → ℂ := fun i j => A (!i) j * A i (!j) * A (!i) (!j)
  let Ds : Config d L (n + 2) → ℂ := A false false * A false true * A true false * A true true
  have hA : ∀ i j, IsAnalytic (A i j) := fun i j => an_pullback hD _
  have hB : ∀ i j, IsAnalytic (B i j) := fun i j => an_pullback hF _
  have hcof : ∀ i j, IsAnalytic (cof i j) := fun i j => an_mul (an_mul (hA _ _) (hA _ _)) (hA _ _)
  have hDs : IsAnalytic Ds := an_mul (an_mul (an_mul (hA _ _) (hA _ _)) (hA _ _)) (hA _ _)
  have hAc : ∀ i j, A i j * cof i j = Ds := by
    rintro (_ | _) (_ | _) <;> simp only [cof, Ds, Bool.not_false, Bool.not_true] <;> ring
  have hrec := rectangle W hn m q D F hD hF h A B cof Ds (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i j => an_mem_test (hcof i j)) hAc (an_mem_test hDs)
  have hG : IsAnalytic (mixed fun i j => B i j * cof i j) := by
    have hc := fun i j => an_mul (hB i j) (hcof i j)
    exact an_add (an_sub (an_sub (hc _ _) (hc _ _)) (hc _ _)) (hc _ _)
  have hU0 : ∀ x y : Torus d L, x - y ∈ farSet d L R → pairU W m x y = 0 := by
    rintro x y ⟨i, hi⟩
    simp [pairU, periodic_eq_zero W i hi]
  have hcd : ∀ k l : Fin (n + 2), Continuous fun Y : Config d L (n + 2) => Y k - Y l :=
    fun k l => (continuous_apply k).sub (continuous_apply l)
  obtain ⟨v, hv⟩ := exists_mem_farSet (L := L) (R := R) hW.dim hW.range
  -- the right side vanishes identically
  have hG0 : (mixed fun i j => B i j * cof i j) = 0 := by
    have hO : IsOpen {Y : Config d L (n + 2) | ∀ i j, Y (cx hn i) - Y (cy hn j) ∈ farSet d L R} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_farSet.preimage (hcd _ _)
    refine an_eq_zero_of_isOpen hG hO ?_ (eq_zero_on_of_ae (an_continuous hG) hO ?_)
    · obtain ⟨Y, h1, h2⟩ := exists_corners (n := n) hn (fun _ => (0 : Torus d L)) fun _ => v
      refine ⟨Y, fun i j => ?_⟩
      rw [h1, h2, zero_sub]
      exact neg_mem_farSet hv
    · filter_upwards [hrec] with Y hY hYO
      rw [← hY]
      simp only [mixed, hU0 _ _ (hYO _ _)]
      simp
  obtain ⟨w, hw⟩ := exists_periodic_ne_zero (L := L) W hW.ne_zero hW.range
  have hDs0 : Ds = 0 := by
    have hO : IsOpen {Y : Config d L (n + 2) | ∀ i,
        0 < W.periodic L w * W.periodic L (Y (cx hn i) - Y (cy hn i)) ∧
          Y (cx hn i) - Y (cy hn (!i)) ∈ farSet d L R} := by
      simp only [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i => IsOpen.and ?_
        (isOpen_farSet.preimage (hcd _ _))
      exact isOpen_lt continuous_const
        (continuous_const.mul ((W.continuous_periodic (L := L)).comp (hcd _ _)))
    refine an_eq_zero_of_isOpen hDs hO ?_ (eq_zero_on_of_ae (an_continuous hDs) hO ?_)
    · obtain ⟨Y, h1, h2⟩ := exists_corners (n := n) hn (fun i => if i then v else w)
        fun j => if j then w + v else 0
      have hww : 0 < W.periodic L w * W.periodic L w := mul_self_pos.2 hw
      refine ⟨Y, ?_⟩
      rintro (_ | _)
      · simp only [h1, h2, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, sub_zero]
        refine ⟨hww, ?_⟩
        rw [sub_add_cancel_left]
        exact neg_mem_farSet hv
      · simp only [h1, h2, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, sub_zero]
        refine ⟨?_, hv⟩
        rw [sub_add_cancel_right, NYMomentum.A.periodic_neg]
        exact hww
    · have hβ' : ∀ᵐ Y : Config d L (n + 2), ∀ l, βs ≤ m.β (Y l) :=
        ae_all_iff.2 fun l => C.ae_eval m.lower l
      filter_upwards [hrec, hβ'] with Y hY hYβ hYO
      rw [hG0, Pi.zero_apply] at hY
      refine (mul_eq_zero.1 hY).resolve_left fun hS => ?_
      have e1 := hU0 _ _ (hYO false).2
      have e2 := hU0 _ _ (hYO true).2
      simp only [Bool.not_false, Bool.not_true] at e1 e2
      simp only [mixed, e1, e2, sub_zero] at hS
      simp only [pairU] at hS
      rw [← Complex.ofReal_add, Complex.ofReal_eq_zero] at hS
      have p1 := mul_pos (add_pos_of_pos_of_nonneg (hβ.trans_le (hYβ (cx hn false)))
        (hβ.le.trans (hYβ (cy hn false)))) (hYO false).1
      have p2 := mul_pos (add_pos_of_pos_of_nonneg (hβ.trans_le (hYβ (cx hn true)))
        (hβ.le.trans (hYβ (cy hn true)))) (hYO true).1
      have h3 := congrArg (fun r => 2 * W.periodic L w * r) hS
      simp only [mul_zero] at h3
      nlinarith
  have hsurj : ∀ i j, A i j = 0 → D = 0 := by
    intro i j h0
    funext X
    have h1 := congrFun h0 (Function.extend (corner hn i j) X 0)
    change D (_ ∘ corner hn i j) = 0 at h1
    rwa [glue_comp (corner_injective hn i j)] at h1
  rcases an_eq_zero_or_of_mul (an_mul (an_mul (hA _ _) (hA _ _)) (hA _ _)) (hA _ _) hDs0 with h1 | h1
  · rcases an_eq_zero_or_of_mul (an_mul (hA _ _) (hA _ _)) (hA _ _) h1 with h2 | h2
    · rcases an_eq_zero_or_of_mul (hA _ _) (hA _ _) h2 with h3 | h3
      · exact hsurj _ _ h3
      · exact hsurj _ _ h3
    · exact hsurj _ _ h2
  · exact hsurj _ _ h1

end NYMomentum.G

end
