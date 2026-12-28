module

public import NYMomentum.Defs.IsMomentum
public import NYMomentum.Lib.C.PlaneWaveBasis

/-!
# The momentum relation

`IsMomentum ψ Dψ` is a closed linear relation, and `ψ` determines `Dψ`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace NYMomentum.C

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ}

theorem isMomentum_zero : IsMomentum (0 : L2 d L n) 0 := fun j i K => by
  simp [coeff_zero]

theorem isMomentum_add {f g : L2 d L n} {Df Dg : Fin n → Fin d → L2 d L n}
    (hf : IsMomentum f Df) (hg : IsMomentum g Dg) : IsMomentum (f + g) (Df + Dg) := fun j i K => by
  rw [Pi.add_apply, Pi.add_apply, coeff_add, coeff_add, hf, hg, mul_add]

theorem isMomentum_sub {f g : L2 d L n} {Df Dg : Fin n → Fin d → L2 d L n}
    (hf : IsMomentum f Df) (hg : IsMomentum g Dg) : IsMomentum (f - g) (Df - Dg) := fun j i K => by
  rw [Pi.sub_apply, Pi.sub_apply, coeff_sub, coeff_sub, hf, hg, mul_sub]

theorem isMomentum_smul (c : ℂ) {f : L2 d L n} {Df : Fin n → Fin d → L2 d L n}
    (hf : IsMomentum f Df) : IsMomentum (c • f) (c • Df) := fun j i K => by
  rw [Pi.smul_apply, Pi.smul_apply, coeff_smul, coeff_smul, hf]; ring

/-- A function has at most one momentum. -/
theorem isMomentum_unique {f : L2 d L n} {D D' : Fin n → Fin d → L2 d L n}
    (h : IsMomentum f D) (h' : IsMomentum f D') : D = D' := by
  funext j i
  exact ext_coeff fun K => by rw [h, h']

/-- The momentum relation is closed. -/
theorem isMomentum_of_tendsto {f : ℕ → L2 d L n} {D : ℕ → Fin n → Fin d → L2 d L n}
    (h : ∀ k, IsMomentum (f k) (D k)) {f₀ : L2 d L n} {D₀ : Fin n → Fin d → L2 d L n}
    (hf : Tendsto f atTop (𝓝 f₀)) (hD : ∀ j i, Tendsto (fun k => D k j i) atTop (𝓝 (D₀ j i))) :
    IsMomentum f₀ D₀ := fun j i K => by
  have h1 := ((continuous_coeff K).tendsto _).comp (hD j i)
  have h2 := (((continuous_coeff K).tendsto _).comp hf).const_mul
    ((momentum L (K j)).ofLp i : ℂ)
  exact tendsto_nhds_unique h1 (h2.congr fun k => (h k j i K).symm)

end NYMomentum.C

end
