# Errata and deviations

This page lists where the Lean statements and proofs differ from the printed sources, and why. An *erratum* is a printed assertion that is false. A *deviation* is a deliberate difference that is not an error of the source: a reading of text that leaves a choice open, a stronger or more explicit statement, or a different proof of the same statement.

Sources:

- **[R]** M. Rosenzweig, *On the high-momentum hypothesis of Nachtergaele and Yau*, Hexagon 2612.09658, version 1. Line numbers (l.) refer to the file [`paper/NY_Momentum_20261227_1317_MST.tex`](../paper/NY_Momentum_20261227_1317_MST.tex); numbers of theorems and equations are those of the PDF.
- **[NY]** B. Nachtergaele and H.-T. Yau, *Derivation of the Euler equations from quantum dynamics*, Comm. Math. Phys. 243 (2003), 485-540, in the version arXiv:math-ph/0209027v2. Only the construction of the momentum cutoff on p. 20 is formalized.

| Source | Errata | Deviations |
|---|---|---|
| [R] | 0 | 12 in statements, 27 in proofs |
| [NY], p. 20 | 1 (in property 1 for `\|p\| ≥ 2M`, the only part examined) | 3 in statements |

No erratum was found in [R], and no statement of [R] was weakened. The erratum in [NY] concerns one step of a construction. It is no refutation of the conditional theorem of [NY] on the Euler equations, and it affects no theorem of [R], as explained below.

## [R]

### Errata

None.

### Deviations in statements

1. **l. 203-204, the periodized interaction.** `W_L` is defined as the sum of `W` over all translates by the lattice. If `L > 2R` it equals `W` on the centred cube, as the text says; this is the theorem [`periodic_eq`](../lean/NYMomentum/Frozen/PeriodicEq.lean). In Example 7.5, where `L < 2R`, only the sum over translates gives `W_L = 1`.
2. **l. 1355, 1368 and all limits `L → ∞`.** The volume tends to infinity along an arbitrary sequence of real numbers `L_j`. Constants may depend on the sequence.
3. **l. 284-292, Corollary 1.2.** The initial state is any grand-canonical state with a self-adjoint, number-preserving exponent and a finite partition function. This is the hypothesis of the corollary; formula (2.16) of [NY] is not transcribed. The local form at time zero (l. 305-307) is a separate theorem, [`c_NY_local`](../lean/NYMomentum/Frozen/CNYLocal.lean).
4. **l. 381-415, Remark 1.5.** Proved in every dimension `d ≥ 1`; the text has `d = 3`. The box is the centred cube.
5. **l. 516-517.** The text says that a smooth compactly supported potential need not have a Fourier transform with a power law. The Lean theorem says that it never has one ([`no_power_law`](../lean/NYMomentum/Frozen/NoPowerLaw.lean)).
6. **l. 1010-1022, Lemma 4.1.** Stated for arbitrary families of functions, with a gain `δ` that is uniform over the family. This contains the case of a sequence.
7. **l. 1386-1387, tightness.** The kinetic energy is assumed to be bounded only in the time average, which is the weakest form of the hypothesis. In Theorem 5.1, tightness is required from some index on.
8. **l. 1906-1914, Remark 5.2.** The Lean theorem gives both conclusions of Theorem 5.1, (5.3) and (5.4), for states at a single time. The terms `B` and `J` are limits of mollified expressions, and the static equation is assumed for every limit of the translation averages.
9. **l. 2070-2076, general initial data.** The energy of a general state is given by `⟨H + B𝒩⟩ - B⟨𝒩⟩`, where `H + B𝒩 ≥ 0`.
10. **l. 1946-1963 and 2108-2123, Corollary 6.1 and Proposition 6.2.** Existence of the Gibbs states is part of the conclusion. The bounds (6.17) hold for all sufficiently large `L`. Proposition 6.2 and the part of Corollary 6.4 that concerns it are one theorem, [`weak`](../lean/NYMomentum/Frozen/Weak.lean), because they share the constant `ε_*`. No continuity of `W₀` and `W₁` is assumed.
11. **l. 2501-2508, Proposition 7.1(i).** The time may depend on `L`. The text states the limit for a fixed time.
12. **Small extensions.** The set in Remark 1.4 (l. 1325-1344) is constructed without `W ≢ 0` and `L > 2R`. The example of an interaction with negative values (l. 2383-2389) is given for `d ≥ 1`. Remark 7.3 holds for every `n` and `L`, and Example 7.5 for every `W` with `W_L = 1`. The statements on the cutoff in Section 7.3 hold for every power `|p|^j`, not only `j = 2, 3`, and along every subsequence.

### Assertions that the text states without proof

Some assertions of [R] are stated there without a proof, or with a short reason. Those in the coverage map are proved in Lean. The main ones are the absence of a power law (l. 516-517, item 5 above), the compact resolvent of the operator in Example 7.4 (l. 2709, [`ex_cos_operator`](../lean/NYMomentum/Frozen/ExCosOperator.lean)), and the derivative of the logarithm of the partition function in Remark 6.3 (l. 2440-2445, [`energy_derivative`](../lean/NYMomentum/Frozen/EnergyDerivative.lean)).

### Deviations in proofs

The formal proofs follow the structure of the proofs in [R]. The main differences are listed here. The statements are not affected.

| # | Place in [R] | Printed argument | Formal proof |
|---|---|---|---|
| 1 | Lemma 4.3, l. 1122-1178 | negative Sobolev norm of the difference quotient | bounds on the Fourier coefficients |
| 2 | Lemma 4.3, l. 1187-1205 | mollification after the rectangle step | mollification before it, with the law of a sum of four uniform variables |
| 3 | Lemma 4.3, l. 1207-1223 | test against a localized conjugate function | division by the averaged potential term |
| 4 | Lemma 4.3, l. 1245-1257 | Jensen's inequality in the last step | Fubini's theorem for null sets, one coordinate at a time |
| 5 | l. 1398-1401 | trace-norm estimate of the change of all occupations | conservation of the total occupation |
| 6 | Theorem 5.1, l. 1424-1445 | smooth weight in time | triangular weight |
| 7 | Theorem 5.1, l. 1478-1506 | GNS space of the limit functional | Hilbert space built from bounded sequences along an ultrafilter |
| 8 | Theorem 5.1, l. 1526-1719 | cutoff in the particle number and the field at a point | finite momentum cutoff, compared with the mollified field |
| 9 | Theorem 5.1, l. 1830-1859 | polynomial approximation of `h/W` on two balls | pointwise division by `W(x - z)` where it is not zero |
| 10 | Theorem 5.1, l. 1870-1887 | orthonormal basis of a cube | disjoint translates of one test function |
| 11 | Corollary 6.1, l. 2004-2024 | Slater determinant of plane waves (canonical case) | the localized packets of the grand-canonical case, at a fixed density |
| 12 | Corollary 6.1, l. 2026-2036; Proposition 6.2, l. 2189-2192 | packets separated by more than `R` | packets with disjoint supports, with interaction energy at most a constant times their number |
| 13 | Proposition 6.2, l. 2160-2172 | partition into small cubes | integral of the squared particle number in balls |
| 14 | Proposition 6.2, l. 2210-2262, 2367-2370 | restriction to at most `m` particles, then `m → ∞` | bound for each eigenvector, uniform in the particle number, summed with the Gibbs weights |
| 15 | Proposition 6.2, l. 2264-2292 | Cauchy-Schwarz inequality in both variables | Young's inequality with a fixed parameter |
| 16 | Proposition 6.2, l. 2294-2349 | momentum cutoff that depends on the mean oscillation | fixed momentum cutoff, then `L → ∞` |
| 17 | Proposition 6.2, l. 2352-2378 | approximation of `ξ₀/β₀` by a smooth vector field | difference quotient at a fixed distance and continuity of translations in `L²` |
| 18 | l. 2383-2389 | radial function with integral zero | autocorrelation of an odd pair of bumps |
| 19 | l. 2394-2408 | sine modes in two small cubes | smooth packets with disjoint supports on a planar grid |
| 20 | Remark 6.3, l. 2445-2447 | invariance of domain | convexity of `log Z` and injectivity of its gradient |
| 21 | Section 7 and Proposition 7.1 | basis of Slater determinants | commutation relation of the Gibbs weight with the creation operators |
| 22 | Proposition 7.1(i), l. 2592-2604 | uniform convergence and Riemann sums | dominated convergence of step functions |
| 23 | Proposition 7.1(ii), l. 2608-2625 | multiplication by the squared modulus of the determinant | multiplication by a power of the determinant |
| 24 | Proposition 7.1(ii), l. 2629-2653 | elliptic regularity | a smooth quotient of analytic functions is analytic |
| 25 | Example 7.5, l. 2746-2751 | conditioning on the other occupations | commutation of the Gibbs operator with the creation operator |
| 26 | Finite trace on each sector, and existence of the Gibbs state for `W ≥ 0`, l. 888-893 | min-max principle and product formula | bound of the trace on each sector by the Peierls-Jensen inequality |
| 27 | Entropy inequality, l. 2048-2053 | Jensen's inequality, twice | Jensen's inequality in the plane-wave expansion, then `t ≤ e^t - 1` for each eigenvalue |

Item 20 replaces the theorem cited in the text. The statement of Remark 6.3 is the printed one; continuity of the map to the conserved densities is assumed as in the text, but the formal proof does not use it.

### Hypotheses that the formal proofs do not use

The statements keep the hypotheses of the text. The proofs do not use the following ones: `a > 0` in (1.9), (2.1) and (2.2); `n ≥ 1` in the lemma on jets ([`l_jets`](../lean/NYMomentum/Frozen/LJets.lean)); the continuity of the limit in Corollary 4.2 for `p = ∞`; the measurability of `A` in Theorem 1.3(ii); `K > 0` in Theorem 1.3(i); `n ≥ 2` in Remark 1.4; `d ≥ 1` in the example after Theorem 5.1, in Remark 7.3 and for the independence in Section 7; `β_* > 0` for the limit of (6.16); constancy of `β₀` and `ξ₀ = 0` in Example 7.2; `c₀ = 0` in the bounds of Example 7.4; nonnegativity of `φ` in the construction of `W` in Example 7.5; that the cutoff is real in the last part of the formula for the error in the current.

## [NY], p. 20

Section 7.3 of [R] uses the bound `|φ̂_M(p)| ≤ e^{-M²}` for `|p| ≥ 2M`, quoted from [NY]. The theorems on Section 7.3 assume this bound for the cutoff. The library [`NYSupplement`](../lean/NYSupplement.lean) goes one step further and examines the construction in [NY]. It is not part of [R].

### Errata

1. **p. 20, "Let λ = e^{M²}. Then we can check easily the properties 1 and 2."** Kind: missing hypothesis. The construction takes a smooth `g` supported in `|x| ≤ 2` with `ĝ(p) ≤ C[1 + p²]^{-3}`, sets `g_λ(x) = g(x/λ)λ^{-3/2}`, takes `h_M` with `ĥ_M(p) = 1` for `|p| ≤ M` and `ĥ_M(p) = 0` for `|p| ≥ 2M`, and defines `φ_M = (g_λ ∗ g_λ)h_M`. Property 1 contains `|φ̂_M(p)| ≤ e^{-M²}` for `|p| ≥ 2M`. For an arbitrary such `ĥ_M` this does not follow. For every real even `g ≠ 0` there is `c > 0` such that for every large `M` there is a smooth `ĥ_M` with values in `[0, 1]` that satisfies the two conditions, with `|φ̂_M(p)| ≥ c` at some `p` with `|p| = 2M`; the reason is that `ĥ_M` may fall from 1 to 0 in a layer of width of order `e^{-M²}`. This is the theorem [`cutoff_bound_fails`](../lean/NYSupplement/Frozen/CutoffBoundFails.lean).

   Correction: the slope of `ĥ_M` has to be controlled. If `ĥ_M(p) = χ(p/M)` for one fixed smooth `χ`, then the bound holds for all large `M` ([`cutoff_bound_eventually`](../lean/NYSupplement/Frozen/CutoffBoundEventually.lean), with an explicit threshold in [`cutoff_bound_scaled`](../lean/NYSupplement/Frozen/CutoffBoundScaled.lean)). For a general `ĥ_M` with Lipschitz constant `K`, the bound holds with the factor `K` times a moment of `ĝ` ([`cutoff_bound`](../lean/NYSupplement/Frozen/CutoffBound.lean)).

   Effect: a cutoff obtained by scaling one profile, `ĥ_M(p) = χ(p/M)`, has the high-frequency property, that is the bound in property 1 for `|p| ≥ 2M`, for large `M`; a steeper `ĥ_M` need not have it. The other properties stated in [NY] are not examined here, see below, so nothing is said about whether this `φ_M` has all of them. The erratum is no refutation of the conditional theorem of [NY] on the Euler equations. No theorem of [R] is affected. The statements of Section 7.3 of [R] hold for this cutoff without further assumption ([`ny_cutoff_weight`](../lean/NYSupplement/Frozen/NyCutoffWeight.lean), [`ny_cutoff_weight_fixed`](../lean/NYSupplement/Frozen/NyCutoffWeightFixed.lean), [`ny_current_error`](../lean/NYSupplement/Frozen/NyCurrentError.lean)).

### Deviations in statements

1. The source calls `h_M` smooth. This is automatic, since `ĥ_M` has bounded support. The Lean definition requires `ĥ_M` to be smooth, which the source does not say; this makes the counterexample stronger, and restricts the positive results to smooth `ĥ_M`.
2. The Lean theorems hold in every dimension `d`, with the factor `λ^{-d/2}` in place of `λ^{-3/2}`. The counterexample needs `d ≥ 1`.
3. The decay of `ĝ` is not assumed, because it follows from the other assumptions ([`seed_decay`](../lean/NYSupplement/Frozen/SeedDecay.lean)).

### Not formalized

Property 1 for `|p| ≤ M`, property 2 on the support of `φ_M`, the remark that the integral of `φ_M` is 1, and the last display on the concentration of `h_M` are not formalized, and nothing is claimed about them here.

## What is not formalized

- The derivation of the Euler equations in [NY], its assumptions other than Assumption I and the high-momentum assumption (2.19), and its Theorem 2.1. The formal content of the sentence that this theorem is vacuous in the interacting continuum setting is Corollary 1.2 of [R].
- The correspondence of the generator (3.1) of [R] with the formulas (2.6)-(2.16) of [NY] (l. 850-859), apart from the identity for the potential energy.
- The comparison with the literature in Section 1.4 of [R], apart from the three mathematical statements listed in the [coverage map](COVERAGE.md).
- Some remarks in the text of [R], among them: for `n` large compared with `L^d`, there is no configuration with all pairs at distance greater than `R` (l. 574-575, 701-703); `div(β∇ψ)` need not be a function (l. 817-819); the probability of a fixed particle number may tend to zero in the thermodynamic limit (l. 184-185, 446-447, 1348); local Gibbs states need not be stationary for `H` (l. 1920-1921, 2127-2128); and `ψ = βP` in the rest frame, cited from [NY] (l. 2436-2437).
- The open questions at the end of [R].
