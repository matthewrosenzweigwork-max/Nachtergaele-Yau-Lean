module

public import NYMomentum.Lib.B.OccupationFourier
public import NYMomentum.Lib.E.Modes
public import NYMomentum.Lib.I.StateTrace
public import NYMomentum.Defs.KineticCurrent
public import NYMomentum.Defs.GradField
public import NYMomentum.Defs.LapField

/-!
# Fields over finitely many modes and their integrals over the torus (tex 2786-2811)
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.N

open B

section General

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Integral of a double sum of operators with continuous coefficients. -/
theorem integral_sum_sum_smul {ι : Type*} (S : Finset ι) (c : ι → ι → X → ℂ)
    (hc : ∀ k l, Continuous (c k l)) (M : ι → ι → H →L[ℂ] H) :
    ∫ x, ∑ k ∈ S, ∑ l ∈ S, c k l x • M k l ∂μ = ∑ k ∈ S, ∑ l ∈ S, (∫ x, c k l x ∂μ) • M k l := by
  have hi : ∀ k l, Integrable (fun x => c k l x • M k l) μ := fun k l =>
    Continuous.integrable_of_hasCompactSupport ((hc k l).smul continuous_const)
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hi k l]
  exact Finset.sum_congr rfl fun l _ => integral_smul_const (c k l) (M k l)

omit [CompleteSpace H] in
/-- Integral of a difference of continuous operator-valued functions on a compact space. -/
theorem integral_sub_of_continuous (A B : X → H →L[ℂ] H) (hA : Continuous A) (hB : Continuous B) :
    ∫ x, (A x - B x) ∂μ = ∫ x, A x ∂μ - ∫ x, B x ∂μ :=
  integral_sub (hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end General

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The field `∑_{k ∈ S} u_k e_k(x) a_k`. -/
@[expose] noncomputable def field (S : Finset (Mode d)) (u : Mode d → ℂ) (x : Torus d L) :
    Fock d L →L[ℂ] Fock d L :=
  ∑ k ∈ S, (u k * planeWave1 L k x) • annihilation (pw L k)

theorem gradField_eq (S : Finset (Mode d)) (w : Mode d → ℂ) (i : Fin d) (x : Torus d L) :
    gradField L S w i x = field S (fun k => w k * (Complex.I * (momentum L k).ofLp i)) x := rfl

theorem lapField_eq (S : Finset (Mode d)) (w : Mode d → ℂ) (x : Torus d L) :
    lapField L S w x = field S (fun k => w k * (-(‖momentum L k‖ ^ 2 : ℝ) : ℂ)) x := rfl

theorem continuous_planeWave1 (k : Mode d) : Continuous (planeWave1 L k : Torus d L → ℂ) := by
  unfold planeWave1; fun_prop

/-- Orthogonality of the plane waves. -/
theorem integral_conj_planeWave1_mul (k l : Mode d) :
    ∫ x : Torus d L, conj (planeWave1 L k x) * planeWave1 L l x = if k = l then 1 else 0 := by
  rw [← orthonormal_iff_ite.1 (orthonormal_pw (d := d) (L := L)) k l, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [E.pw_ae (L := L) k, E.pw_ae (L := L) l] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- The product `(field u)^* (field v)` as a double sum. -/
theorem adjoint_field_comp (S : Finset (Mode d)) (u v : Mode d → ℂ) (x : Torus d L) :
    (field S u x).adjoint ∘L field S v x =
      ∑ k ∈ S, ∑ l ∈ S, (conj (u k) * v l * (conj (planeWave1 L k x) * planeWave1 L l x)) •
        ((annihilation (pw L k)).adjoint ∘L annihilation (pw L l)) := by
  have h : (field S u x).adjoint =
      ∑ k ∈ S, conj (u k * planeWave1 L k x) • (annihilation (pw L k)).adjoint := by
    rw [field, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smulₛₗ _ _ _
  rw [h, field, ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.comp_finsetSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  congr 1
  rw [map_mul]; ring

theorem continuous_coef (u v : Mode d → ℂ) (k l : Mode d) : Continuous fun x : Torus d L =>
    conj (u k) * v l * (conj (planeWave1 L k x) * planeWave1 L l x) := by
  have h1 := continuous_planeWave1 (L := L) k
  have h2 := continuous_planeWave1 (L := L) l
  fun_prop

theorem continuous_adjoint_field_comp (S : Finset (Mode d)) (u v : Mode d → ℂ) :
    Continuous fun x : Torus d L => (field S u x).adjoint ∘L field S v x := by
  have h : ∀ w : Mode d → ℂ, Continuous fun x : Torus d L => field S w x := fun w => by
    unfold field
    refine continuous_finsetSum _ fun k _ => ?_
    exact (continuous_const.mul (continuous_planeWave1 k)).smul continuous_const
  exact (ContinuousLinearMap.adjoint.continuous.comp (h u)).clm_comp (h v)

theorem field_mul (S : Finset (Mode d)) (c : ℂ) (u : Mode d → ℂ) (x : Torus d L) :
    field S (fun k => c * u k) x = c • field S u x := by
  rw [field, field, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, mul_smul]

theorem integral_adjoint_field_comp (S : Finset (Mode d)) (u v : Mode d → ℂ) :
    ∫ x : Torus d L, (field S u x).adjoint ∘L field S v x =
      ∑ k ∈ S, (conj (u k) * v k) • occupation L k := by
  simp only [adjoint_field_comp]
  refine (integral_sum_sum_smul S _ (fun k l => continuous_coef u v k l) _).trans ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  have h : ∀ l, (∫ x : Torus d L, conj (u k) * v l * (conj (planeWave1 L k x) * planeWave1 L l x)) •
      ((annihilation (pw L k)).adjoint ∘L annihilation (pw L l)) =
      if k = l then (conj (u k) * v k) • occupation L k else 0 := by
    intro l
    rw [integral_const_mul, integral_conj_planeWave1_mul]
    split_ifs with h
    · subst h; rw [mul_one]; rfl
    · rw [mul_zero, zero_smul]
  simp only [h]
  rw [Finset.sum_ite_eq, ite_eq_left hk]

/-- `∫ ∇a^* Δa = i ∑ |w_p|² p |p|² n_p`. -/
theorem integral_grad_lap (S : Finset (Mode d)) (w : Mode d → ℂ) (i : Fin d) :
    ∫ x : Torus d L, (gradField L S w i x).adjoint ∘L lapField L S w x =
      ∑ k ∈ S, (Complex.I * ((‖w k‖ ^ 2 * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 : ℝ) : ℂ)) •
        occupation L k := by
  simp only [gradField_eq, lapField_eq]
  rw [integral_adjoint_field_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have h : conj (w k) * w k = ((‖w k‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' (w k)
  rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  linear_combination (Complex.I * ((momentum L k).ofLp i : ℂ) * ((‖momentum L k‖ : ℝ) : ℂ) ^ 2) * h

/-- The kinetic current integrates to `(1/2) ∑ |w_p|² p |p|² n_p`. -/
theorem integral_kineticCurrent (S : Finset (Mode d)) (w : Mode d → ℂ) (i : Fin d) :
    ∫ x : Torus d L, kineticCurrent L S w i x =
      ∑ k ∈ S, ((1 / 2 * ‖w k‖ ^ 2 * (momentum L k).ofLp i * ‖momentum L k‖ ^ 2 : ℝ) : ℂ) •
        occupation L k := by
  have e : ∀ x : Torus d L, kineticCurrent L S w i x =
      (field S (fun k => w k * (Complex.I * (momentum L k).ofLp i)) x).adjoint ∘L
          field S (fun k => (-Complex.I / 4) * (w k * (-(‖momentum L k‖ ^ 2 : ℝ) : ℂ))) x -
        (field S (fun k => w k * (-(‖momentum L k‖ ^ 2 : ℝ) : ℂ)) x).adjoint ∘L
          field S (fun k => (-Complex.I / 4) * (w k * (Complex.I * (momentum L k).ofLp i))) x := by
    intro x
    unfold kineticCurrent
    rw [field_mul, field_mul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul,
      ← smul_sub]
    rfl
  simp only [e]
  refine (integral_sub_of_continuous _ _ (continuous_adjoint_field_comp S _ _)
    (continuous_adjoint_field_comp S _ _)).trans ?_
  refine (congrArg₂ (· - ·) (integral_adjoint_field_comp S _ _)
    (integral_adjoint_field_comp S _ _)).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_smul]
  congr 1
  have h : conj (w k) * w k = ((‖w k‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' (w k)
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  linear_combination ((1 / 2 : ℂ) * ((momentum L k).ofLp i : ℂ) * ((‖momentum L k‖ : ℝ) : ℂ) ^ 2) * h
    - ((1 / 2 : ℂ) * ((momentum L k).ofLp i : ℂ) * ((‖momentum L k‖ : ℝ) : ℂ) ^ 2 *
      (conj (w k) * w k)) * Complex.I_sq

end NYMomentum.N

end
