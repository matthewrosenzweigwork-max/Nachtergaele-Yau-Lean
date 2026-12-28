module

public import NYMomentum.Lib.F.MState

/-!
# Exponential approximation of the two-particle expectations by entire functions of the translations

`Q f v = ⟨a(f₃) a(f₂) v, a(f₁) a(f₀) v⟩`, with `f = (f₁, f₂, g₁, g₂)` in the notation of the paper. The four test functions are translated
independently; the translations are the four components `prR k U` of `U ∈ ℝ^{4d}`. For `v = Ω` this is `𝒢`; integrals over `y` of `Q` at
`v = a_{x+y} Ω`, where `x` is one of the four translations, are the terms of `J` after the change of variables of tex 1784-1812.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace NYMomentum.F

open Shared

variable {d : ℕ}

/-- the `k`-th component `ℂ^{4d} → ℂ^d` -/
def prC (k : Fin 4) : EuclideanSpace ℂ (Fin (4 * d)) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun j => z (finProdFinEquiv (k, j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- the `k`-th component `ℝ^{4d} → ℝ^d` -/
def prR (k : Fin 4) (y : EuclideanSpace ℝ (Fin (4 * d))) : Space d := WithLp.toLp 2 fun j => y (finProdFinEquiv (k, j))

/-- the point of `ℝ^{4d}` with given components -/
def joinR (x : Fin 4 → Space d) : EuclideanSpace ℝ (Fin (4 * d)) :=
  WithLp.toLp 2 fun l => x (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2

theorem prR_joinR (x : Fin 4 → Space d) (k : Fin 4) : prR k (joinR x) = x k := by
  ext j
  change x (finProdFinEquiv.symm (finProdFinEquiv (k, j))).1 (finProdFinEquiv.symm (finProdFinEquiv (k, j))).2 = x k j
  rw [Equiv.symm_apply_apply]

theorem prC_realPt (k : Fin 4) (y : EuclideanSpace ℝ (Fin (4 * d))) : prC k (realPt y) = realPt (prR k y) := rfl

theorem prC_neg_realPt (k : Fin 4) (y : EuclideanSpace ℝ (Fin (4 * d))) : (-prC k) (realPt y) = realPt (-prR k y) := by
  ext j
  change -((y (finProdFinEquiv (k, j)) : ℝ) : ℂ) = ((-(y (finProdFinEquiv (k, j))) : ℝ) : ℂ)
  push_cast; rfl

theorem norm_prR_sub_le (k : Fin 4) (y y' : EuclideanSpace ℝ (Fin (4 * d))) : ‖prR k y - prR k y'‖ ≤ ‖y - y'‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have h : ∀ j : Fin d, ‖(prR k y - prR k y') j‖ ^ 2 = ‖(y - y') (finProdFinEquiv (k, j))‖ ^ 2 := fun j => rfl
  simp only [h]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun k => ∑ j : Fin d, ‖(y - y') (finProdFinEquiv (k, j))‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)

namespace MState

variable {κ : Measure (Space d)} (S : MState κ)

/-- `⟨a(f₃) a(f₂) v, a(f₁) a(f₀) v⟩` -/
def Q (f : Fin 4 → Cc d) (v : S.H) : ℂ :=
  ⟪S.an (fs (f 3)) (S.an (fs (f 2)) v), S.an (fs (f 1)) (S.an (fs (f 0)) v)⟫_ℂ

/-- composition of operators -/
theorem mul_apply' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A B : H →L[ℂ] H) (v : H) :
    (A * B) v = A (B v) := rfl

/-- the product of the four cut-off fields as a function of complex translations -/
def mid (N : ℝ) (f : Fin 4 → Cc d) (z : EuclideanSpace ℂ (Fin (4 * d))) : S.H →L[ℂ] S.H :=
  S.cr (cut N (ft (f 2)) (EN N ((-prC 2) z))) * S.cr (cut N (ft (f 3)) (EN N ((-prC 3) z))) *
    (S.an (cut N (fs (f 1)) (EN N (prC 1 z))) * S.an (cut N (fs (f 0)) (EN N (prC 0 z))))

theorem inner_mid (N : ℝ) (f : Fin 4 → Cc d) (U : EuclideanSpace ℝ (Fin (4 * d))) (φ ψ : S.H) :
    ⟪φ, S.mid N f (realPt U) ψ⟫_ℂ =
      ⟪S.an (PN N (fs (tr (prR 3 U) (f 3)))) (S.an (PN N (fs (tr (prR 2 U) (f 2)))) φ),
        S.an (PN N (fs (tr (prR 1 U) (f 1)))) (S.an (PN N (fs (tr (prR 0 U) (f 0)))) ψ)⟫_ℂ := by
  simp only [mid, mul_apply', prC_realPt, prC_neg_realPt, cut_fs, cut_ft, inner_cr, star_PN]
  rfl

theorem hgrow_mid {ι : Type*} {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) {f : ι → Fin 4 → Cc d} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i k, ‖ccLp (f i k)‖ ≤ C) : HGrow n fun i z => S.mid (n i) (f i) z := by
  have h1 : ∀ i, C ≤ C * Real.exp (C * n i) := fun i =>
    le_mul_of_one_le_right hC (Real.one_le_exp (mul_nonneg hC (hn i)))
  have hs : ∀ k (L : Sym d →L[ℂ] (S.H →L[ℂ] S.H)) (ℓ : EuclideanSpace ℂ (Fin (4 * d)) →L[ℂ] EuclideanSpace ℂ (Fin d)),
      HGrow n fun i z => L (cut (n i) (fs (f i k)) (EN (n i) (ℓ z))) := fun k L ℓ =>
    hgrow_cut hn hC (fun i => (norm_fs _).trans_le ((hf i k).trans (h1 i))) ℓ L
  have ht : ∀ k (L : Sym d →L[ℂ] (S.H →L[ℂ] S.H)) (ℓ : EuclideanSpace ℂ (Fin (4 * d)) →L[ℂ] EuclideanSpace ℂ (Fin d)),
      HGrow n fun i z => L (cut (n i) (ft (f i k)) (EN (n i) (ℓ z))) := fun k L ℓ =>
    hgrow_cut hn hC (fun i => (norm_ft _).trans_le ((hf i k).trans (h1 i))) ℓ L
  exact ((ht 2 S.cr _).mul hn (ht 3 S.cr _)).mul hn ((hs 1 S.an _).mul hn (hs 0 S.an _))

/-- the expectation in `Ω` as a linear functional of the operator -/
def ev : (S.H →L[ℂ] S.H) →L[ℂ] ℂ := (innerSL ℂ S.Ω).comp (ContinuousLinearMap.apply ℂ S.H S.Ω)

theorem ev_apply (A : S.H →L[ℂ] S.H) : S.ev A = ⟪S.Ω, A S.Ω⟫_ℂ := rfl

/-- a difference of inner products -/
theorem norm_inner_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {X X' Y Y' : H} {e a b : ℝ}
    (hX : ‖X - X'‖ ≤ e) (hY : ‖Y - Y'‖ ≤ e) (ha : ‖Y‖ ≤ a) (hb : ‖X'‖ ≤ b) :
    ‖⟪X', Y'⟫_ℂ - ⟪X, Y⟫_ℂ‖ ≤ (a + b) * e := by
  have e1 : ⟪X', Y'⟫_ℂ - ⟪X, Y⟫_ℂ = -(⟪X - X', Y⟫_ℂ + ⟪X', Y - Y'⟫_ℂ) := by
    rw [inner_sub_left, inner_sub_right]; ring
  have he : 0 ≤ e := (norm_nonneg _).trans hX
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  rw [e1, norm_neg]
  calc _ ≤ ‖X - X'‖ * ‖Y‖ + ‖X'‖ * ‖Y - Y'‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ e * a + b * e := by gcongr
    _ = _ := by ring

variable [IsFiniteMeasure κ]

/-- the size of the cutoff error -/
def err (κ : Measure (Space d)) (N : ℝ) : ℝ := (1 + ‖oneN d N‖) * √(δ κ N)

omit [IsFiniteMeasure κ] in
theorem sqrt_δ_le_err (N : ℝ) : √(δ κ N) ≤ err κ N :=
  le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))

omit [IsFiniteMeasure κ] in
theorem err_nonneg (N : ℝ) : 0 ≤ err κ N := (Real.sqrt_nonneg _).trans (sqrt_δ_le_err N)

/-- the cutoff error in `𝒢` -/
theorem norm_ev_mid_sub_le (N : ℝ) {f : Fin 4 → Cc d} {C : ℝ} (hC : 0 ≤ C) (h2 : ∀ k, ‖ccLp (f k)‖ ≤ C) (h1 : ∀ k, n1 (f k) ≤ C)
    (U : EuclideanSpace ℝ (Fin (4 * d))) :
    ‖S.ev (S.mid N f (realPt U)) - S.Q (fun k => tr (prR k U) (f k)) S.Ω‖ ≤ 4 * C ^ 4 * err κ N := by
  have hu : ∀ k, ‖fs (tr (prR k U) (f k))‖ ≤ C := fun k => by rw [norm_fs, norm_ccLp_tr]; exact h2 k
  have hc : ∀ k, ∀ᵐ ξ, ‖fs (tr (prR k U) (f k)) ξ‖ ≤ C := fun k =>
    (ae_norm_fs_le _).mono fun ξ h => h.trans ((n1_tr _ _).trans_le (h1 k))
  have hP : ∀ k, ‖PN N (fs (tr (prR k U) (f k)))‖ ≤ C := fun k => (norm_PN_le _ _).trans (hu k)
  have hd : ∀ k l, ‖S.an (fs (tr (prR k U) (f k))) (S.an (fs (tr (prR l U) (f l))) S.Ω) -
      S.an (PN N (fs (tr (prR k U) (f k)))) (S.an (PN N (fs (tr (prR l U) (f l)))) S.Ω)‖ ≤ 2 * C ^ 2 * err κ N := by
    intro k l
    refine (S.norm_pair_sub_le _ _ hC hC (hc l) (hc k) N).trans ?_
    calc _ ≤ (C * C + C * C) * err κ N := by
          gcongr
          · exact hu l
          · exact hu k
          · exact sqrt_δ_le_err N
      _ = _ := by ring
  have hb : ∀ {u v : Sym d}, ‖u‖ ≤ C → ‖v‖ ≤ C → ‖S.an u (S.an v S.Ω)‖ ≤ C ^ 2 := by
    intro u v hu hv
    refine (S.norm_an_an_le v u S.Ω).trans ?_
    rw [S.norm_Ω, mul_one, sq]
    gcongr
  rw [ev_apply, inner_mid]
  refine (norm_inner_sub_le (hd 3 2) (hd 1 0) (hb (hu 1) (hu 0)) (hb (hP 3) (hP 2))).trans (le_of_eq ?_)
  ring

/-- the cutoff error in the integrand of `J` -/
theorem norm_ev_third_sub_le (N : ℝ) {f : Fin 4 → Cc d} {C : ℝ} (hC : 0 ≤ C) (h2 : ∀ k, ‖ccLp (f k)‖ ≤ C)
    (h1 : ∀ k, n1 (f k) ≤ C) (U : EuclideanSpace ℝ (Fin (4 * d))) (x : Space d) :
    ‖S.ev (S.cr (wave N (-x)) * S.mid N f (realPt U) * S.an (wave N x)) -
      S.Q (fun k => tr (prR k U) (f k)) (S.vec x)‖ ≤ 6 * C ^ 4 * √(κ.real Set.univ) * err κ N := by
  have hu : ∀ k, ‖fs (tr (prR k U) (f k))‖ ≤ C := fun k => by rw [norm_fs, norm_ccLp_tr]; exact h2 k
  have hc : ∀ k, ∀ᵐ ξ, ‖fs (tr (prR k U) (f k)) ξ‖ ≤ C := fun k =>
    (ae_norm_fs_le _).mono fun ξ h => h.trans ((n1_tr _ _).trans_le (h1 k))
  have hP : ∀ k, ‖PN N (fs (tr (prR k U) (f k)))‖ ≤ C := fun k => (norm_PN_le _ _).trans (hu k)
  have hd : ∀ k l, ‖S.an (fs (tr (prR k U) (f k))) (S.an (fs (tr (prR l U) (f l))) (S.vec x)) -
      S.an (PN N (fs (tr (prR k U) (f k)))) (S.an (PN N (fs (tr (prR l U) (f l)))) (S.an (wave N x) S.Ω))‖ ≤
        2 * C ^ 2 * err κ N := by
    intro k l
    refine (S.norm_third_sub_le _ _ (wave N x) (S.vec x) hC hC (hc l) (hc k) N).trans ?_
    rw [S.norm_vec_sub_wave]
    have e1 := norm_wave_le N x
    have e2 := norm_nonneg (oneN d N)
    calc _ ≤ C * C * √(δ κ N) + ‖oneN d N‖ * (C * C + C * C) * √(δ κ N) := by
          gcongr
          · exact hu k
          · exact hu l
          · exact hu l
          · exact hu k
      _ ≤ 2 * C ^ 2 * √(δ κ N) + 2 * C ^ 2 * (‖oneN d N‖ * √(δ κ N)) := by
          have : 0 ≤ C ^ 2 * √(δ κ N) := by positivity
          nlinarith
      _ = _ := by rw [err]; ring
  have hv : ‖S.an (wave N x) S.Ω‖ ≤ 2 * √(κ.real Set.univ) := by
    have e1 : √(δ κ N) ≤ √(κ.real Set.univ) := Real.sqrt_le_sqrt (measureReal_mono (Set.subset_univ _))
    have e2 := norm_le_norm_add_norm_sub (S.vec x) (S.an (wave N x) S.Ω)
    rw [S.norm_vec_sub_wave, S.norm_vec] at e2
    linarith
  have hb : ∀ {u v : Sym d} {ψ : S.H} {r : ℝ}, ‖u‖ ≤ C → ‖v‖ ≤ C → ‖ψ‖ ≤ r → ‖S.an u (S.an v ψ)‖ ≤ C ^ 2 * r := by
    intro u v ψ r hu hv hr
    refine (S.norm_an_an_le v u ψ).trans ?_
    rw [sq]
    gcongr
  rw [ev_apply, mul_apply', mul_apply', inner_cr, star_wave, neg_neg, inner_mid]
  refine (norm_inner_sub_le (hd 3 2) (hd 1 0) (hb (hu 1) (hu 0) (S.norm_vec x).le) (hb (hP 3) (hP 2) hv)).trans (le_of_eq ?_)
  ring

omit [IsFiniteMeasure κ] in
/-- an exponentially small error in the sense of (e:sparse), including the polynomial factor of (e:thirdcut) -/
theorem err_le {N : ℕ → ℝ} (hN : ∀ i, 0 ≤ N i) {C c : ℝ} (hc : 0 < c) (h : ∀ i, √(δ κ (N i)) ≤ C * Real.exp (-c * N i)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ i, err κ (N i) ≤ C' * Real.exp (-(c / 2) * N i) := by
  obtain ⟨A, hA, hA'⟩ := norm_oneN_le d (half_pos hc)
  refine ⟨A * |C|, by positivity, fun i => ?_⟩
  calc err κ (N i) ≤ (A * Real.exp (c / 2 * N i)) * (|C| * Real.exp (-c * N i)) := by
        refine mul_le_mul (hA' _ (hN i)) ((h i).trans ?_) (Real.sqrt_nonneg _) (by positivity)
        gcongr; exact le_abs_self C
    _ = A * |C| * (Real.exp (c / 2 * N i) * Real.exp (-c * N i)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- `𝒢` as a function of the four translations is exponentially approximated (1755-1762, 1779-1783). -/
theorem eapprox_pair {N : ℕ → ℝ} (hN : ∀ i, 0 ≤ N i) {C' c : ℝ} (hc : 0 < c)
    (herr : ∀ i, err κ (N i) ≤ C' * Real.exp (-c * N i)) (f : Fin 4 → Cc d) :
    EApprox N fun U => S.Q (fun k => tr (prR k U) (f k)) S.Ω := by
  obtain ⟨C, hC, h2, h1⟩ : ∃ C, 0 ≤ C ∧ (∀ k, ‖ccLp (f k)‖ ≤ C) ∧ ∀ k, n1 (f k) ≤ C := by
    refine ⟨∑ k, (‖ccLp (f k)‖ + n1 (f k)), Finset.sum_nonneg fun k _ => add_nonneg (norm_nonneg _) (n1_nonneg _), ?_, ?_⟩ <;>
    · intro k
      have := Finset.single_le_sum (f := fun k => ‖ccLp (f k)‖ + n1 (f k))
        (fun k _ => add_nonneg (norm_nonneg _) (n1_nonneg _)) (Finset.mem_univ k)
      linarith [norm_nonneg (ccLp (f k)), n1_nonneg (f k)]
  refine ⟨fun i z => S.ev (S.mid (N i) f z), (S.hgrow_mid hN (f := fun _ => f) hC fun _ => h2).clm hN S.ev,
    4 * C ^ 4 * C', c, hc, fun i U => (S.norm_ev_mid_sub_le (N i) hC h2 h1 U).trans ?_⟩
  rw [mul_assoc (4 * C ^ 4)]
  gcongr
  exact herr i

end MState

end NYMomentum.F

end
