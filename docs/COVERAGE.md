# Coverage

Every theorem of the libraries `NYMomentum` and `NYSupplement` that states a claim of the sources, with its place in the source. Line numbers refer to [`paper/NY_Momentum_20261227_1317_MST.tex`](../paper/NY_Momentum_20261227_1317_MST.tex), numbers of theorems and equations to the PDF. "NY" is Nachtergaele and Yau, arXiv:math-ph/0209027v2.

The link leads to the theorem in the library. The same statement, with the definitions behind it in one file, is in the directory of `lean/NYComparator` that is named in the heading; there the namespace is `NYMomentumComparator`. Each of the two directories contains one configuration for `lake comparator`. Besides the theorems below, a configuration names the auxiliary lemmas that are needed to write down the definitions, 21 in `FixedVolume` and 22 in `GibbsStates`; sixteen of them occur in both.

All numbered results of the paper are covered:

| Paper | Theorems |
|---|---|
| Theorem 1.1 | `main_i`, `main_i_stationary`, `main_ii` |
| Corollary 1.2 | `c_NY`, `c_NY_local` |
| Theorem 1.3 | `time_i`, `time_ii`, `time_ii_stationary` |
| Remark 1.4 | `r_sparse_example`, `r_sparse_uncountable` |
| Remark 1.5 | `r_literal`, `r_literal_plancherel`, `one_particle` |
| Lemmas 2.1, 2.2, Remark 2.3 | `l_analytic`, `l_pair`, `r_prescribe` |
| Lemma 3.1 | `l_jets` |
| Lemma 4.1, Corollary 4.2, Lemma 4.3 | `lem_spread`, `cor_unique`, `cor_unique_sup`, `lem_two` |
| Theorem 5.1, Remark 5.2 | `t_large`, `r_static` |
| Corollary 6.1 | `c_gibbs_grand`, `c_gibbs_canonical` |
| Proposition 6.2, Corollary 6.4 | `weak`, `c_iterated_large` |
| Remark 6.3 | `r_inverse`, `energy_derivative` |
| Proposition 7.1 | `p_free_i`, `p_free_introweak`, `p_free_rigid`, `p_free_analytic` |
| Examples 7.2, 7.4, 7.5, Remark 7.3 | `ex_bump`, `ex_cos`, `ex_cos_operator`, `ex_box_exists`, `ex_box`, `r_poly` |

What is not formalized is listed at the end of [Errata and deviations](ERRATA-AND-DEVIATIONS.md#what-is-not-formalized).

## Sections 1 to 5: `NYComparator/FixedVolume`, 51 theorems

| # | Place in the source | Lines | Theorem | Content |
|---|---|---|---|---|
| 1 | Section 1.1 | 250-256 | [`assumptionI_standing`](../lean/NYMomentum/Frozen/AssumptionIStanding.lean) | Assumption I of Nachtergaele and Yau and `L > 2R` imply the standing assumption (1.5): `W(0) ≥ W₀(0) > 0`. |
| 2 | (1.9) | 244-248 | [`compare_weights`](../lean/NYMomentum/Frozen/CompareWeights.lean) | `e^{a\|p\|} ≤ e^{a²/(4c)} e^{c\|p\|²}`. |
| 3 | Section 1.1 | 203-204 | [`periodic_eq`](../lean/NYMomentum/Frozen/PeriodicEq.lean) | If `L > 2R`, the periodization `W_L` agrees with `W` on the centred cube. |
| 4 | Corollary 1.2 | 284-292 | [`c_NY`](../lean/NYMomentum/Frozen/CNY.lean) | For Assumption I, `L > 2R` and any grand-canonical state with a self-adjoint, number-preserving exponent, the high-momentum bound (1.8) fails on `[0, T₀L]`, even with constants depending on `L`. |
| 5 | Corollary 1.2, last sentence of the proof | 305-307 | [`c_NY_local`](../lean/NYMomentum/Frozen/CNYLocal.lean) | For local Gibbs states, (1.8) already fails at time zero. |
| 6 | Theorem 1.1(i) | 268-275 | [`main_i`](../lean/NYMomentum/Frozen/MainI.lean) | If there are at least two particles with positive probability, the exponential moment `M_a(Γ(t))` has infinite integral over every time interval of positive length. |
| 7 | Theorem 1.1(i), stationary states | 276-277 | [`main_i_stationary`](../lean/NYMomentum/Frozen/MainIStationary.lean) | A stationary state with the same property has `M_a(Γ) = ∞` for every `a > 0`. |
| 8 | Theorem 1.1(ii) | 278-281 | [`main_ii`](../lean/NYMomentum/Frozen/MainIi.lean) | Every grand-canonical local Gibbs state, and every canonical one with at least two particles, has `M_a(Γ) = ∞` for every `a > 0`. |
| 9 | Theorem 1.3(i) | 343-349 | [`time_i`](../lean/NYMomentum/Frozen/TimeI.lean) | Only finitely many times in a bounded interval have `M_a(t) ≤ K`; at most countably many have a finite exponential moment. |
| 10 | Theorem 1.3(ii) | 350-359 | [`time_ii`](../lean/NYMomentum/Frozen/TimeIi.lean) | Outside a set of times of Hausdorff dimension zero, `e^{bM} R_t(M) → ∞` for every `b > 0`. The same holds for the tail integrated over any set of times of positive measure. |
| 11 | Theorem 1.3(ii), stationary states | 362-364 | [`time_ii_stationary`](../lean/NYMomentum/Frozen/TimeIiStationary.lean) | For a stationary state, `e^{bM} R(M) → ∞` for every `b > 0`. |
| 12 | Section 1.3 | 418-419 | [`truncated_le_gaussian`](../lean/NYMomentum/Frozen/TruncatedLeGaussian.lean) | The Gaussian sum over `\|p\| ≤ K` is at most the full sum of (1.8). |
| 13 | Remark 1.5 | 386-389 | [`one_particle`](../lean/NYMomentum/Frozen/OneParticle.lean) | The one-particle density matrix exists, is unique, and satisfies `0 ≤ γ ≤ 1`. |
| 14 | Remark 1.5 | 381-415 | [`r_literal`](../lean/NYMomentum/Frozen/RLiteral.lean) | With the integral over all real momenta, the Gaussian moment is infinite for every state that has a particle with positive probability, also for the free gas. |
| 15 | Remark 1.5, first display | 389-400 | [`r_literal_plancherel`](../lean/NYMomentum/Frozen/RLiteralPlancherel.lean) | `(2π)^{-d} ∫ ⟨u_p, γu_p⟩ dp = Tr γ = Tr(Γ𝒩)`, as an identity in `[0, ∞]`. |
| 16 | Remark 1.4, example | 366-379 | [`r_sparse_example`](../lean/NYMomentum/Frozen/RSparseExample.lean) | The measure `∑_j e^{-r_j²} δ_{r_{j+1}}` has no exponential moment, yet its tail beyond `r_j` is at most `2e^{-r_j²}`, which also beats the factor (1.12) along `M = r_j`. |
| 17 | Remark 1.4 and the end of Section 4 | 366-369, 1325-1344 | [`r_sparse_uncountable`](../lean/NYMomentum/Frozen/RSparseUncountable.lean) | There is a state of `n ≥ 2` particles for which the times where (1.14) fails for every `b` contain a dense `G_δ` set and are uncountable. |
| 18 | Section 1.4 | 516-517 | [`no_power_law`](../lean/NYMomentum/Frozen/NoPowerLaw.lean) | The Fourier transform of a smooth compactly supported potential has no power law `\|k\|^{-l}` at infinity, not even as a lower bound. |
| 19 | Section 1.4, after (1.21) | 538-549 | [`scattering_tail`](../lean/NYMomentum/Frozen/ScatteringTail.lean) | If `n(p) = A\|p\|^{-4}\|f̂(p)\|²` for `\|p\| > P` with `A > 0` and `f ≠ 0` in `L²` of bounded support, then `n` has no exponential moment. |
| 20 | Section 1.4 | 553-555 | [`two_particle_odd`](../lean/NYMomentum/Frozen/TwoParticleOdd.lean) | A two-particle wave function is odd in the relative coordinate, and its integral over every ball in that coordinate vanishes. |
| 21 | Sections 1.5 and 2 | 566-572, 683-695 | [`two_particle_eigenfunction`](../lean/NYMomentum/Frozen/TwoParticleEigenfunction.lean) | No two-particle eigenfunction of `H` has a finite exponential moment. |
| 22 | (2.1) | 644-651 | [`e_fourier`](../lean/NYMomentum/Frozen/EFourier.lean) | `∑_p e^{a\|p\|} ⟨ψ, n_p ψ⟩ = ‖ψ‖²_{a,n}`. |
| 23 | (2.2) | 653-659 | [`e_positivity`](../lean/NYMomentum/Frozen/EPositivity.lean) | `L^d M_a(Γ)` is the sum of the contributions of all `n`-particle blocks, and is at least `∑_k r_k ‖ψ_k‖²_{a,n}` for the eigenbasis of a block, zero eigenvalues omitted. |
| 24 | Before (2.1) | 644-650 | [`occupation_fourier`](../lean/NYMomentum/Frozen/OccupationFourier.lean) | `n_p` acts on Fourier coefficients as multiplication by the number of `j` with `pⱼ = p`. |
| 25 | Lemma 2.1 | 662-665 | [`l_analytic`](../lean/NYMomentum/Frozen/LAnalytic.lean) | If `‖ψ‖_{a,n} < ∞`, then `ψ` has a jointly real analytic representative. |
| 26 | Lemma 2.2 | 711-719 | [`l_pair`](../lean/NYMomentum/Frozen/LPair.lean) | If `D`, `F` are real analytic and `DU = F` as distributions, `U` being a sum of one-body distributions and the weighted pair interactions, then `D = 0`. |
| 27 | Section 2 | 681-698 | [`homogeneous_infinite`](../lean/NYMomentum/Frozen/HomogeneousInfinite.lean) | A homogeneous grand-canonical Gibbs state, also with a constant momentum multiplier `α`, has `M_a(Γ) = ∞` for every `a > 0`. |
| 28 | Remark 2.3 | 805-813 | [`r_prescribe`](../lean/NYMomentum/Frozen/RPrescribe.lean) | For every time `t` and every `n` there is an `n`-particle state all of whose exponential moments are finite at the time `t`. |
| 29 | Section 3.1 | 860-864 | [`potential_symmetrized`](../lean/NYMomentum/Frozen/PotentialSymmetrized.lean) | `½ ∑_{i≠j} β(xᵢ) W_L(xᵢ - xⱼ) = ∑_{i<j} ½(β(xᵢ) + β(xⱼ)) W_L(xᵢ - xⱼ)`. |
| 30 | Section 3.1 | 865-867 | [`continuous_multipliers`](../lean/NYMomentum/Frozen/ContinuousMultipliers.lean) | Continuous multipliers on the unit torus with strictly positive inverse temperature are admissible. |
| 31 | Section 3.1 | 886 | [`localForm_closed`](../lean/NYMomentum/Frozen/LocalFormClosed.lean) | The form of `K_n` is closed. |
| 32 | Section 3.1 | 884-886 | [`localForm_equiv`](../lean/NYMomentum/Frozen/LocalFormEquiv.lean) | After a constant shift, the form norm is equivalent to the `H¹` norm. |
| 33 | Section 3.1 | 884-888 | [`localForm_lower`](../lean/NYMomentum/Frozen/LocalFormLower.lean) | `K_n ≥ ½β_* T_n - C_n` in the sense of forms. |
| 34 | Section 3.1 | 892 | [`localForm_lower_nonneg`](../lean/NYMomentum/Frozen/LocalFormLowerNonneg.lean) | For `W ≥ 0`, the constant is linear in the particle number, `C_n = Cn`. |
| 35 | Section 3.1 | 888 | [`compactResolvent_localK`](../lean/NYMomentum/Frozen/CompactResolventLocalK.lean) | `K_n` has compact resolvent. |
| 36 | Section 3.1 | 889-893 | [`trace_localK`](../lean/NYMomentum/Frozen/TraceLocalK.lean) | `0 < Tr_n e^{-K_n} < ∞`. |
| 37 | Section 3.1 | 889-891 | [`trace_localK_le`](../lean/NYMomentum/Frozen/TraceLocalKLe.lean) | `Tr_n e^{-K_n} ≤ e^{C_n} Tr_n e^{-β_*T_n/2} < ∞`. |
| 38 | Section 3.1 | 895-898 | [`weak_equation_all_tests`](../lean/NYMomentum/Frozen/WeakEquationAllTests.lean) | The weak equation for `K_n` holds against all test functions, not only the antisymmetric ones. |
| 39 | Lemma 3.1 | 909-914 | [`l_jets`](../lean/NYMomentum/Frozen/LJets.lean) | For an orthonormal basis of real analytic functions, some `m = n + nd + 1` of the rows (3.8) have a determinant that is not identically zero. |
| 40 | Section 3.1 | 892-893 | [`exists_localGibbs_of_nonneg`](../lean/NYMomentum/Frozen/ExistsLocalGibbsOfNonneg.lean) | For `W ≥ 0` the grand-canonical local Gibbs state exists. |
| 41 | Lemma 4.1 | 1010-1022 | [`lem_spread`](../lean/NYMomentum/Frozen/LemSpread.lean) | Exponential smallness on a ball spreads to a larger ball with half the rate. The gain `δ` depends only on the centre, the rate, the tube, the growth bounds and the range of radii. |
| 42 | Corollary 4.2, `0 < p < ∞` | 1055-1066 | [`cor_unique`](../lean/NYMomentum/Frozen/CorUnique.lean) | If holomorphic functions with exponential growth converge exponentially fast in `L^p` on compact sets, with polynomially bounded gradients, then a limit that vanishes on a ball vanishes everywhere. |
| 43 | Corollary 4.2, `p = ∞` | 1055-1066 | [`cor_unique_sup`](../lean/NYMomentum/Frozen/CorUniqueSup.lean) | The same for uniform convergence to a continuous limit, without a bound on the gradients. |
| 44 | Lemma 4.3 | 1106-1114 | [`lem_two`](../lean/NYMomentum/Frozen/LemTwo.lean) | Along no sequence `M → ∞` can the norm of the part of `ψ_t` at momenta above `M` be at most `e^{-cM}` at both of two times `t`, `t + h` with `e^{-cM/2} ≤ \|h\| ≤ e^{-ηcM}`. |
| 45 | Section 5 | 1389-1391 | [`averaged_derivative`](../lean/NYMomentum/Frozen/AveragedDerivative.lean) | The time average of the derivative of a bounded function tends to zero as the interval grows. |
| 46 | Section 5, after (5.1) | 1362-1364 | [`averagedMeasure_mass`](../lean/NYMomentum/Frozen/AveragedMeasureMass.lean) | The mass of the averaged measure (5.1) is the particle number per unit volume at time zero. |
| 47 | Section 5, after (5.1) | 1362-1364 | [`averagedMeasure_stationary`](../lean/NYMomentum/Frozen/AveragedMeasureStationary.lean) | For a stationary state the time average can be omitted. |
| 48 | Theorem 5.1 | 1367-1384 | [`t_large`](../lean/NYMomentum/Frozen/TLarge.lean) | If the measures (5.1) are tight with masses bounded above and below, and the time intervals do not shrink to zero, then every weak limit has the tail (5.3) and no exponential moment, and the truncated moments (5.4) diverge. |
| 49 | Section 5 | 1386-1387 | [`tight_of_kinetic`](../lean/NYMomentum/Frozen/TightOfKinetic.lean) | A uniform bound on the time average of the kinetic energy per unit volume gives tightness. |
| 50 | Section 5 | 1393-1415 | [`shrinking_interval`](../lean/NYMomentum/Frozen/ShrinkingInterval.lean) | The condition on the time intervals is needed: for filled Fermi balls and intervals shorter than `1/L`, the measures are tight with a compactly supported limit, and (5.3) and (5.4) fail. |
| 51 | Remark 5.2 | 1906-1914 | [`r_static`](../lean/NYMomentum/Frozen/RStatic.lean) | The conclusions of Theorem 5.1 hold for states at a single time, if every limit state satisfies the static equation `K + B + J = 0`. |

## Sections 6 and 7: `NYComparator/GibbsStates`, 34 theorems

| # | Place in the source | Lines | Theorem | Content |
|---|---|---|---|---|
| 52 | Section 6.1 | 1930-1932 | [`stable_of_decomposition`](../lean/NYMomentum/Frozen/StableOfDecomposition.lean) | The decomposition (6.15) implies stability (6.1) with `B = W₁(0)/2`. |
| 53 | Section 6.1 | 1934-1943 | [`stable_periodic`](../lean/NYMomentum/Frozen/StablePeriodic.lean) | Stability passes to the periodized interaction with the same constant, if `L > 2R`. |
| 54 | Corollary 6.1, grand-canonical | 1946-1963 | [`c_gibbs_grand`](../lean/NYMomentum/Frozen/CGibbsGrand.lean) | For a stable `W ≢ 0`, homogeneous grand-canonical Gibbs states exist, and their momentum measures satisfy the conclusions (5.3) and (5.4). |
| 55 | Corollary 6.1, canonical | 1946-1963 | [`c_gibbs_canonical`](../lean/NYMomentum/Frozen/CGibbsCanonical.lean) | The same for canonical Gibbs states with density tending to a positive limit. |
| 56 | (6.13) | 2072-2075 | [`e_conserved`](../lean/NYMomentum/Frozen/EConserved.lean) | `⟨T⟩_t ≤ ⟨H + B𝒩⟩_t = ⟨H + B𝒩⟩₀`. |
| 57 | Section 6.1 | 2070-2076 | [`general_data`](../lean/NYMomentum/Frozen/GeneralData.lean) | For a stable `W`, bounds `cV ≤ ⟨𝒩⟩₀ ≤ CV` and `⟨H⟩₀ ≤ CV` suffice for Theorem 5.1. Here `homK W L 1 (-B) 0` is `H + B𝒩 ≥ 0`, and given the bound on `⟨𝒩⟩₀` the bound on `⟨H + B𝒩⟩₀` is the one on `⟨H⟩₀`. |
| 58 | Section 6.2, after (6.16) | 2103-2105 | [`variation_tendsto_zero`](../lean/NYMomentum/Frozen/VariationTendstoZero.lean) | For continuous `β₀` the variation (6.16) tends to zero. |
| 59 | Proposition 6.2 and Corollary 6.4 | 2108-2123, 2459-2470, 2670-2673 | [`weak`](../lean/NYMomentum/Frozen/Weak.lean) | Local Gibbs states with multipliers `(ζ₀, ξ₀, β₀)(x/L)`: if the variation (6.16) is eventually below some `ε_*`, or `W ≥ 0`, then for large `L` the state exists and satisfies (6.17), its initial and its time-averaged momentum measures satisfy (5.3) and (5.4), and the last two conclusions are Corollary 6.4: (6.41) at time zero, and failure of (1.18) with constants independent of `K`. For constant multipliers, (6.41) at time zero is the last statement of Example 7.2. `ε_*` depends only on `W`, its decomposition, `R`, `d`, `β_*`. |
| 60 | Section 6.2, discontinuous inverse temperature | 2383-2389 | [`decomposable_negative`](../lean/NYMomentum/Frozen/DecomposableNegative.lean) | Interactions with the decomposition (6.15) can take negative values. |
| 61 | Section 6.2, discontinuous inverse temperature | 2380-2420 | [`discontinuous_beta`](../lean/NYMomentum/Frozen/DiscontinuousBeta.lean) | If `d ≥ 2` and `W` takes a negative value, there are piecewise constant inverse temperatures, bounded below by one, for which the partition function is infinite for every `L > 2R`. |
| 62 | Remark 6.3 | 2440-2445 | [`energy_derivative`](../lean/NYMomentum/Frozen/EnergyDerivative.lean) | `-∂₄ log Z_L = ⟨H⟩`; the energy is written as `⟨H + B𝒩⟩ - B⟨𝒩⟩`. |
| 63 | Remark 6.3 | 2423-2452 | [`r_inverse`](../lean/NYMomentum/Frozen/RInverse.lean) | If the map from the multipliers to the conserved densities, the gradient of `ψ = lim L^{-3} log Z_L` with a minus sign in the energy component, is continuous and injective on an open set, then its inverse is continuous, and continuous densities in its image come from continuous multipliers, for which (6.16) tends to zero. |
| 64 | Corollary 6.4, measures of Theorem 5.1 | 2459-2470 | [`c_iterated_large`](../lean/NYMomentum/Frozen/CIteratedLarge.lean) | For the measures of Theorem 5.1, the truncated moments (6.41) diverge if the volume limit is taken before `K → ∞`. |
| 65 | Section 7 | 2482 | [`free_independent`](../lean/NYMomentum/Frozen/FreeIndependent.lean) | In the homogeneous free gas the occupation numbers are independent. |
| 66 | Section 7 | 2482-2491 | [`homogeneous_free`](../lean/NYMomentum/Frozen/HomogeneousFree.lean) | The homogeneous free gas: the Gibbs state exists, its occupations are the Fermi-Dirac ones, and the Gaussian bound holds for `0 < c < β/2`, uniformly in `L ≥ 1`. |
| 67 | Proposition 7.1(i), (7.3) | 2494-2508 | [`p_free_i`](../lean/NYMomentum/Frozen/PFreeI.lean) | Free gas with nonconstant multipliers: the truncated Gaussian moment converges to the phase-space integral, at all times; the time may depend on `L`. |
| 68 | Proposition 7.1(i), "in particular" | 2508 | [`p_free_introweak`](../lean/NYMomentum/Frozen/PFreeIntroweak.lean) | Hence (1.18) holds for the free gas, for `0 < c < β_*/2` and with a constant independent of `K`. |
| 69 | Proposition 7.1(ii) | 2509-2512 | [`p_free_rigid`](../lean/NYMomentum/Frozen/PFreeRigid.lean) | If the free gas has a finite exponential moment at fixed `L`, then each multiplier that is constant on an open set is constant. |
| 70 | Proposition 7.1(ii), smooth multipliers | 2512-2513 | [`p_free_analytic`](../lean/NYMomentum/Frozen/PFreeAnalytic.lean) | Under the same assumption, smooth multipliers are real analytic. |
| 71 | Example 7.2 | 2656-2674 | [`ex_bump`](../lean/NYMomentum/Frozen/ExBump.lean) | The two limits do not commute: for constant `β₀`, `ξ₀ = 0` and a smooth `ζ₀ ≠ 0` that vanishes on an open set, the limit `L → ∞` first gives a finite value, while at fixed `L` every exponential and every Gaussian moment is infinite. |
| 72 | Remark 7.3 | 2681-2700 | [`r_poly`](../lean/NYMomentum/Frozen/RPoly.lean) | For smooth `W` and fixed `L`, `n`, the canonical Gibbs state has all polynomial moments. |
| 73 | Example 7.4, the recurrence | 2703-2732 | [`ex_cos`](../lean/NYMomentum/Frozen/ExCos.lean) | Nonzero square summable solutions of the recurrence satisfy `A^{-j}/(j!)² ≤ \|c_j\| ≤ A^j/(j!)²` for large `j`; all their exponential moments are finite and all Gaussian ones infinite. |
| 74 | Example 7.4, the operator | 2703-2732 | [`ex_cos_operator`](../lean/NYMomentum/Frozen/ExCosOperator.lean) | The operator with potential `v cos(2π(x₁ - x₂)/L)` on odd functions has an orthonormal basis of eigenfunctions with eigenvalues tending to infinity; the coefficients of every eigenfunction satisfy the recurrence, and its exponential moments are finite, its Gaussian ones infinite. |
| 75 | Example 7.5, the potential | 2734-2740 | [`ex_box_exists`](../lean/NYMomentum/Frozen/ExBoxExists.lean) | `W = φ * 1_{[-L/2, L/2]}` is an admissible interaction with `R = L/2 + δ`, it is not zero, and `W_L = 1`. |
| 76 | Example 7.5, the bound | 2741-2751 | [`ex_box`](../lean/NYMomentum/Frozen/ExBox.lean) | If `W_L = 1`, then `V_n = n(n-1)/2`, the Gibbs state exists, `N_p ≤ e^{βμ - β\|p\|²/2}`, and the Gaussian bound holds for `c < β/2`. So `L > 2R` cannot be dropped in Theorem 1.1. |
| 77 | Section 7.3 | 2756-2764 | [`cutoff_liminf`](../lean/NYMomentum/Frozen/CutoffLiminf.lean) | Along a subsequence with a weak limit, `e^{bM} liminf_L ν_L(\|p\| > M) → ∞` as `M → ∞`. |
| 78 | Section 7.3 | 2765-2766 | [`no_exponential_subsequence`](../lean/NYMomentum/Frozen/NoExponentialSubsequence.lean) | No `C, b > 0` and `M_i → ∞` satisfy `limsup_L ν_L(\|p\| > M_i) ≤ C e^{-bM_i}` for all `i`; also along subsequences in `L`. |
| 79 | Section 7.3 | 2771-2783 | [`cutoff_weight`](../lean/NYMomentum/Frozen/CutoffWeight.lean) | For functions with `\|φ̂_M(p)\| ≤ e^{-M²}` for `\|p\| ≥ 2M`, `e^{bM}` times either error integral against a weak limit tends to infinity. |
| 80 | Section 7.3 | 2784 | [`cutoff_weight_fixed`](../lean/NYMomentum/Frozen/CutoffWeightFixed.lean) | At fixed volume the same holds at every time at which (1.14) holds. |
| 81 | Section 7.3 | 2775-2781 | [`cutoff_lower`](../lean/NYMomentum/Frozen/CutoffLower.lean) | The two lower bounds for the cutoff error, for every function with `\|φ̂(p)\| ≤ e^{-M²}` for `\|p\| ≥ 2M` and every power `\|p\|^j`. |
| 82 | Section 7.3 | 2786-2796 | [`current_smeared`](../lean/NYMomentum/Frozen/CurrentSmeared.lean) | The two integrals of the field derivatives over the torus, for finitely many modes; smearing both fields inserts the factor `\|φ̂\|²`. |
| 83 | Section 7.3 | 2797-2804 | [`current_error`](../lean/NYMomentum/Frozen/CurrentError.lean) | If the third moment is finite, the sum over all modes converges absolutely and gives the mean error of the kinetic current; it vanishes for symmetric occupations and a real even cutoff. |
| 84 | Section 7.3 | 2805-2811 | [`current_tested`](../lean/NYMomentum/Frozen/CurrentTested.lean) | The current tested against a smooth function `g`, for finitely many modes. |
| 85 | Section 7.3 | 2812 | [`current_offdiagonal`](../lean/NYMomentum/Frozen/CurrentOffdiagonal.lean) | The terms with `p ≠ q` can contribute: an example with a nonzero sum. |

## The cutoff of Nachtergaele and Yau: `NYComparator/GibbsStates`, 10 theorems

| # | Place in the source | Lines | Theorem | Content |
|---|---|---|---|---|
| 86 | NY, p. 20 |  | [`ft_ftInv`](../lean/NYSupplement/Frozen/FtFtInv.lean) | The function `h_M = ftInv ĥ_M` has the Fourier transform `ĥ_M`. |
| 87 | NY, p. 20 |  | [`seed_decay`](../lean/NYSupplement/Frozen/SeedDecay.lean) | The decay which the source requires of `ĝ` holds for every smooth `g` supported in `\|x\| ≤ 2`. |
| 88 | NY, p. 20 |  | [`seedMoment_integrable`](../lean/NYSupplement/Frozen/SeedMomentIntegrable.lean) | The moment in the constant of `cutoff_bound` is a convergent integral. |
| 89 | NY, p. 20, property 1 for `\|p\| ≥ 2M` |  | [`cutoff_bound`](../lean/NYSupplement/Frozen/CutoffBound.lean) | `\|φ̂_M(p)\| ≤ K · m(g) · e^{-M²}` for `\|p\| ≥ 2M`, if `ĥ_M` has the Lipschitz constant `K`; `m(g)` is `seedMoment g`. |
| 90 | NY, p. 20, property 1 for `\|p\| ≥ 2M` |  | [`cutoff_bound_scaled`](../lean/NYSupplement/Frozen/CutoffBoundScaled.lean) | The printed bound `\|φ̂_M(p)\| ≤ e^{-M²}` for `ĥ_M(p) = χ(p/M)` and every `M > 0` with `M ≥ Lip(χ) · m(g)`. |
| 91 | NY, p. 20, property 1 for `\|p\| ≥ 2M` |  | [`cutoff_bound_eventually`](../lean/NYSupplement/Frozen/CutoffBoundEventually.lean) | The printed bound for one fixed profile, `ĥ_M(p) = χ(p/M)`, and all large `M`. |
| 92 | NY, p. 20, property 1 for `\|p\| ≥ 2M` |  | [`cutoff_bound_fails`](../lean/NYSupplement/Frozen/CutoffBoundFails.lean) | The construction alone does not give the printed bound: for every real even `g ≠ 0` there is `c > 0` such that for every large `M` some admissible smooth `ĥ_M` with values in `[0, 1]` has `\|φ̂_M(p)\| ≥ c > e^{-M²}` at a point with `\|p\| = 2M`. |
| 93 | Section 7.3 with the cutoff of NY, p. 20 | 2771-2783 | [`ny_cutoff_weight`](../lean/NYSupplement/Frozen/NyCutoffWeight.lean) | `cutoff_weight` for `φ_M` built from one profile, `ĥ_M(p) = χ(p/M)`; the bound on `φ̂_M` is proved, not assumed. |
| 94 | Section 7.3 with the cutoff of NY, p. 20 | 2784 | [`ny_cutoff_weight_fixed`](../lean/NYSupplement/Frozen/NyCutoffWeightFixed.lean) | `cutoff_weight_fixed` for the same cutoff. |
| 95 | Section 7.3 with the cutoff of NY, p. 20 | 2797-2804 | [`ny_current_error`](../lean/NYSupplement/Frozen/NyCurrentError.lean) | `current_error` for the same cutoff. The threshold for `M` depends only on `g` and `χ`; for real even `g`, `χ` and symmetric occupations the error vanishes. |
