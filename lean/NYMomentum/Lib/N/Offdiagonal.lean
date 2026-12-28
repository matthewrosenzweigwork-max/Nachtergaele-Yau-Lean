module

public import NYMomentum.Lib.N.Tested
public import NYMomentum.Lib.H.Pure
public import NYMomentum.Lib.C.SectorCoeff

/-!
# A state with a nonzero off-diagonal contribution to the tested current (tex 2812)
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.N

open B

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- `L^{-d} ∫ e^{imx} = δ_{m0}`. -/
theorem integral_fourier_prod (m : Mode d) :
    ((L : ℂ) ^ d)⁻¹ * ∫ x : Torus d L, ∏ i, AddCircle.fourier (m i) (x i) =
      if 0 = m then 1 else 0 := by
  rw [← integral_conj_planeWave1_mul (L := L) 0 m, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [conj_planeWave1_mul, Pi.zero_apply, sub_zero]

/-- There is a unit vacuum vector. -/
theorem exists_vacuum : ∃ χ : sector d L 0, ‖χ‖ = 1 := by
  have h : A.planeBasis d L 0 (fun j => Fin.elim0 j) ∈ sector d L 0 := by
    refine (C.mem_sector_iff_coeff _).2 fun σ K => ?_
    have hσ : σ = 1 := Subsingleton.elim _ _
    subst hσ
    simp
  exact ⟨⟨_, h⟩, (A.planeBasis d L 0).orthonormal.1 _⟩

/-- A pure one-particle state whose two-point function links two different modes. -/
theorem exists_offdiagonal_state (p q : Mode d) (hpq : p ≠ q) :
    ∃ Γ : DensityMatrix d L, ContinuousLinearMap.trace
      (Γ.op ∘L (annihilation (pw L p)).adjoint ∘L annihilation (pw L q)) ≠ 0 := by
  obtain ⟨χ, hχ⟩ := exists_vacuum (d := d) (L := L)
  set Ω : Fock d L := lp.single 2 0 χ with hΩ
  have hΩ1 : ‖Ω‖ = 1 := by rw [hΩ, lp.norm_single (by simp), hχ]
  set F : H1 d L := pw L p + pw L q with hF
  set Φ : Fock d L := (annihilation F).adjoint Ω with hΦ
  -- both annihilators map `Φ` to the vacuum
  have hann : ∀ g : H1 d L, ⟪g, F⟫_ℂ = 1 → annihilation g Φ = Ω := by
    intro g hg
    have h := congrArg (fun T : Fock d L →L[ℂ] Fock d L => T Ω) (car F g)
    change annihilation g Φ + (annihilation F).adjoint (annihilation g Ω) = ⟪g, F⟫_ℂ • Ω at h
    have h0 : annihilation g Ω = 0 := annihilation_single_zero g χ
    rwa [h0, map_zero, add_zero, hg, one_smul] at h
  have hon := orthonormal_iff_ite.1 (orthonormal_pw (d := d) (L := L))
  have hp : annihilation (pw L p) Φ = Ω := hann _ <| by
    rw [hF, inner_add_right, hon, hon, ite_eq_left rfl, ite_eq_right hpq, add_zero]
  have hq : annihilation (pw L q) Φ = Ω := hann _ <| by
    rw [hF, inner_add_right, hon, hon, ite_eq_right hpq.symm, ite_eq_left rfl, zero_add]
  -- `Φ` is a one-particle vector
  set φ : sector d L 1 := creS 0 F χ with hφ
  have hΦφ : Φ = lp.single 2 1 φ := by
    refine lp.ext (funext fun n => ?_)
    cases n with
    | zero =>
      rw [hΦ, creation_zero, lp.single_apply_ne _ _ _ (by simp)]
    | succ n =>
      rw [hΦ, creation_succ]
      cases n with
      | zero => rw [hΩ, lp.single_apply_self, lp.single_apply_self]
      | succ n =>
        rw [hΩ, lp.single_apply_ne _ _ _ (by simp), lp.single_apply_ne _ _ _ (by simp), map_zero]
  have hφ0 : ‖φ‖ ≠ 0 := by
    intro h
    have h1 : Φ = 0 := by
      rw [hΦφ, norm_eq_zero.1 h]
      exact lp.single_zero 2 _
    rw [h1, map_zero] at hp
    rw [← hp, norm_zero] at hΩ1
    exact zero_ne_one hΩ1
  set r : ℂ := ((‖φ‖⁻¹ : ℝ) : ℂ) with hr
  have hr0 : r ≠ 0 := by
    rw [hr]; exact_mod_cast inv_ne_zero hφ0
  have hψ : ‖r • φ‖ = 1 := by
    rw [norm_smul, hr, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hφ0]
  obtain ⟨Γ, hΓ⟩ := H.exists_isPure (r • φ) hψ
  refine ⟨Γ, ?_⟩
  set Ψ : Fock d L := lp.single 2 1 (r • φ) with hΨ
  have hΨΦ : Ψ = r • Φ := by rw [hΨ, hΦφ, lp.single_smul]
  set X : Fock d L →L[ℂ] Fock d L :=
    (annihilation (pw L p)).adjoint ∘L annihilation (pw L q) with hX
  have e : Γ.op ∘L X = InnerProductSpace.rankOne ℂ Ψ (X.adjoint Ψ) := by
    ext1 Θ
    rw [ContinuousLinearMap.comp_apply, H.op_eq_rankOne hΓ, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  have h2 : ⟪X.adjoint Ψ, Ψ⟫_ℂ = conj r * r := by
    rw [ContinuousLinearMap.adjoint_inner_left, hX, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, hΨΦ, map_smul, map_smul, hp, hq]
    refine (inner_smul_left (𝕜 := ℂ) Ω (r • Ω) r).trans ?_
    have h3 : ⟪Ω, r • Ω⟫_ℂ = r * ⟪Ω, Ω⟫_ℂ := inner_smul_right (𝕜 := ℂ) Ω Ω r
    have h4 : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ1]; simp
    rw [h3, h4, mul_one]
  change ContinuousLinearMap.trace (Γ.op ∘L X) ≠ 0
  rw [e, ContinuousLinearMap.trace_rankOne, h2]
  exact mul_ne_zero ((map_ne_zero _).2 hr0) hr0

theorem offdiagonal (hd : 1 ≤ d) : ∃ (Γ : DensityMatrix d L) (g : Torus d L → ℂ) (i : Fin d)
    (S : Finset (Mode d)),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin d → ℝ => g fun i => (x i : AddCircle L)) ∧
    ∑ p ∈ S, ∑ q ∈ S.erase p, (((momentum L p).ofLp i * ‖momentum L q‖ ^ 2 : ℝ) : ℂ) *
        (((L ^ d)⁻¹ : ℂ) * ∫ x : Torus d L, g x * ∏ i, AddCircle.fourier (q i - p i) (x i)) *
        ContinuousLinearMap.trace (Γ.op ∘L
          (annihilation (pw L p)).adjoint ∘L annihilation (pw L q)) ≠ 0 := by
  set i : Fin d := ⟨0, hd⟩ with hi
  set p : Mode d := Pi.single i 1 with hp
  set q : Mode d := Pi.single i 2 with hq
  have hpq : p ≠ q := by
    intro h
    have := congrFun h i
    simp [hp, hq] at this
  obtain ⟨Γ, hΓ⟩ := exists_offdiagonal_state (L := L) p q hpq
  refine ⟨Γ, fun x => AddCircle.fourier (-1) (x i), i, {p, q}, ?_, ?_⟩
  · simp only [AddCircle.fourier_coe_apply]
    have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin d → ℝ => ((x i : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) i)
    exact ((contDiff_const.mul h).div_const _).cexp
  -- the character `g · e^{i(q - p)x}`
  have hg : ∀ (a b m : Mode d), Pi.single i (-1) + (b - a) = m → ∀ x : Torus d L,
      AddCircle.fourier (-1) (x i) * ∏ j, AddCircle.fourier (b j - a j) (x j) =
        ∏ j, AddCircle.fourier (m j) (x j) := by
    intro a b m hm x
    have h1 : AddCircle.fourier (-1) (x i) =
        ∏ j, AddCircle.fourier ((Pi.single i (-1) : Mode d) j) (x j) := by
      rw [Finset.prod_eq_single i]
      · rw [Pi.single_eq_same]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, AddCircle.fourier_zero]
      · simp
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hm, Pi.add_apply, Pi.sub_apply, AddCircle.fourier_add]
  have h1 : Pi.single i (-1) + (q - p) = (0 : Mode d) := by
    rw [hp, hq, ← Pi.single_sub, ← Pi.single_add]; norm_num
  have h2 : (0 : Mode d) ≠ Pi.single i (-1) + (p - q) := by
    intro h
    have := congrFun h i
    simp [hp, hq] at this
  have hs : ({p, q} : Finset (Mode d)).erase p = {q} := by
    rw [Finset.erase_insert]; simpa using hpq
  have hs' : ({p, q} : Finset (Mode d)).erase q = {p} := by
    rw [Finset.pair_comm, Finset.erase_insert]; simpa using hpq.symm
  rw [Finset.sum_pair hpq, hs, hs', Finset.sum_singleton, Finset.sum_singleton]
  have e1 : (∫ x : Torus d L, AddCircle.fourier (-1) (x i) * ∏ j, AddCircle.fourier (q j - p j) (x j)) =
      ∫ x : Torus d L, ∏ j, AddCircle.fourier ((0 : Mode d) j) (x j) :=
    integral_congr_ae (.of_forall (hg p q 0 h1))
  have e2 : (∫ x : Torus d L, AddCircle.fourier (-1) (x i) * ∏ j, AddCircle.fourier (p j - q j) (x j)) =
      ∫ x : Torus d L, ∏ j, AddCircle.fourier ((Pi.single i (-1) + (p - q) : Mode d) j) (x j) :=
    integral_congr_ae (.of_forall (hg q p _ rfl))
  rw [e1, e2, integral_fourier_prod, integral_fourier_prod, ite_eq_left rfl, ite_eq_right h2,
    mul_one, mul_zero, zero_mul, add_zero]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero ?_ (pow_ne_zero _ ?_))) hΓ
  · have hL : 0 < L := Fact.out
    simp [momentum, hp, hL.ne', Real.pi_ne_zero]
  · rw [norm_ne_zero_iff]
    intro h
    have hL : 0 < L := Fact.out
    have := congrArg (fun v : Space d => v.ofLp i) h
    simp [momentum, hq, hL.ne', Real.pi_ne_zero] at this

end NYMomentum.N

end
