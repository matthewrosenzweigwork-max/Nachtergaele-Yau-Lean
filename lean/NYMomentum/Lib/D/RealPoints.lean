module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import NYMomentum.Defs.ExpGrowth
public import NYMomentum.Defs.RealPt
public import NYMomentum.Defs.Tube

/-!
# Real points of the tube

Linearity and norm of the embedding `ℝᴰ → ℂᴰ`, and the values of a holomorphic function on the
tube along complex lines through real points.
-/

public section

namespace NYMomentum.D

variable {D : ℕ}

/-- The real-point embedding preserves addition. -/
theorem realPt_add (y z : EuclideanSpace ℝ (Fin D)) : realPt (y + z) = realPt y + realPt z := by
  ext i
  simp [realPt]

/-- The real-point embedding preserves real scalar multiples. -/
theorem realPt_smul (t : ℝ) (y : EuclideanSpace ℝ (Fin D)) :
    realPt (t • y) = (t : ℂ) • realPt y := by
  ext i
  simp [realPt]

/-- The real-point embedding is an isometry. -/
theorem norm_realPt (y : EuclideanSpace ℝ (Fin D)) : ‖realPt y‖ = ‖y‖ := by
  simp [EuclideanSpace.norm_eq, realPt]

/-- The real-point embedding is continuous. -/
theorem continuous_realPt : Continuous (realPt : EuclideanSpace ℝ (Fin D) → _) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)

/-- The imaginary part of a point on a complex line with real base point and direction. -/
theorem norm_im_line (p e : EuclideanSpace ℝ (Fin D)) (ζ : ℂ) :
    ‖(WithLp.toLp 2 fun i => ((realPt p + ζ • realPt e) i).im : EuclideanSpace ℝ (Fin D))‖
      = |ζ.im| * ‖e‖ := by
  have h : (WithLp.toLp 2 fun i => ((realPt p + ζ • realPt e) i).im : EuclideanSpace ℝ (Fin D))
      = ζ.im • e := by
    ext i
    simp [realPt, Complex.mul_im]
  rw [h, norm_smul, Real.norm_eq_abs]

/-- Real points belong to every tube of positive width. -/
theorem realPt_mem_tube {τ : ℝ} (hτ : 0 < τ) (y : EuclideanSpace ℝ (Fin D)) :
    realPt y ∈ tube D τ := by
  have h : (WithLp.toLp 2 fun i => ((realPt y) i).im : EuclideanSpace ℝ (Fin D)) = 0 := by
    ext i
    simp
  change ‖(WithLp.toLp 2 fun i => ((realPt y) i).im : EuclideanSpace ℝ (Fin D))‖ < τ
  rw [h, norm_zero]
  exact hτ

/-- The tube is open. -/
theorem isOpen_tube (D : ℕ) (τ : ℝ) : IsOpen (tube D τ) := by
  refine isOpen_lt ?_ continuous_const
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).norm
  exact Complex.continuous_im.comp (PiLp.continuous_apply 2 _ i)

/-- A function holomorphic on a tube is continuous on the real points. -/
theorem continuous_comp_realPt {τ M : ℝ} (hτ : 0 < τ) {G : Set (EuclideanSpace ℂ (Fin D)) → ℝ}
    {B : EuclideanSpace ℂ (Fin D) → ℂ} (hB : ExpGrowth τ G M B) :
    Continuous fun y : EuclideanSpace ℝ (Fin D) => B (realPt y) :=
  hB.holo.continuousOn.comp_continuous continuous_realPt (realPt_mem_tube hτ)

end NYMomentum.D

end
