# On the high-momentum hypothesis of Nachtergaele and Yau

**Matthew Rosenzweig**

This repository contains the paper

> *On the high-momentum hypothesis of Nachtergaele and Yau*, Hexagon 2612.09658 ([PDF](paper/NY_Momentum_20261227_1317_MST.pdf), [TeX](paper/NY_Momentum_20261227_1317_MST.tex))

and a formalization of its results in Lean 4, with [Mathlib](https://github.com/leanprover-community/mathlib4) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti).

## The result

In [*Derivation of the Euler equations from quantum dynamics*](https://arxiv.org/abs/math-ph/0209027v2) (2003), Nachtergaele and Yau derive the compressible Euler equations from the Schrödinger evolution of spinless fermions. One of their assumptions is a Gaussian bound on the momentum distribution: on a torus of side $L$, with $N_p(t)$ the mean occupation of the momentum $p$ at time $t$,

$$\sup_{0\le t\le T_0L}\ \frac1{L^3}\sum_p e^{c|p|^2}N_p(t)\le C\qquad\text{for some } c>0 .$$

The paper shows that this bound contradicts their assumptions on the interaction and on the initial state.

- **Theorem 1.1 and Corollary 1.2.** Let the interaction be continuous, even, not zero and of range $R<L/2$. If there are at least two particles with positive probability, then even the exponential moment $L^{-d}\sum_p e^{a|p|}N_p(t)$ has infinite integral over every time interval, for every $a>0$. For local Gibbs states it is infinite at time zero. So the Gaussian bound fails on every torus with $L>2R$, where $R$ is the range of the interaction.
- **Theorem 1.3.** The exponential moments are infinite except possibly at countably many times. Outside a set of times of Hausdorff dimension zero, the momentum tail is larger than $e^{-bM}$ for every $b>0$ and all large $M$.
- **Theorem 5.1, Corollary 6.1, Proposition 6.2.** For an interaction that is not zero, the same lower bound on the tail holds in the thermodynamic limit. It holds for time averages over intervals that do not shrink, if the averaged momentum distributions are tight and the density stays bounded and away from zero; for homogeneous Gibbs states of stable interactions; and for local Gibbs states with continuous multipliers, if the interaction has the decomposition (6.15). So the bound also fails if the volume tends to infinity before the momentum cutoff is removed (Corollary 6.4).
- **Proposition 7.1.** For the free gas, the Gaussian bound holds in this order of limits.

The paper does not refute the theorem of Nachtergaele and Yau, which is conditional on the bound, and gives no counterexample to the convergence to the Euler equations. The derivation of the Euler equations for the interacting gas remains open.

## The formalization

The results of the paper are stated and proved in Lean: 85 theorems, which cover every numbered result and the main claims made in the text between them. What is not formalized is listed at the end of [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md#what-is-not-formalized). Ten more theorems concern the momentum cutoff which the paper quotes from p. 20 of Nachtergaele and Yau. The [coverage map](docs/COVERAGE.md) lists for each theorem its place in the source, its Lean name and its file. No proof is missing, and the only axioms are the three standard ones of Lean (`propext`, `Classical.choice`, `Quot.sound`).

| Directory | Content |
|---|---|
| [`lean/NYComparator`](lean/NYComparator) | All statements in two files that need only Mathlib and Tau Ceti: [`FixedVolume/Challenge.lean`](lean/NYComparator/FixedVolume/Challenge.lean) (Sections 1 to 5) and [`GibbsStates/Challenge.lean`](lean/NYComparator/GibbsStates/Challenge.lean) (Sections 6 and 7, and the cutoff). **Start here** to read what is proved. |
| [`lean/NYMomentum`](lean/NYMomentum) | The library for the paper. `Defs` has the definitions, `Frozen` the 85 theorems, `Lib` the proofs, `Provider` the link between a theorem and its proof, `Support` the lemmas that are needed inside definitions. |
| [`lean/NYSupplement`](lean/NYSupplement) | The ten theorems on the cutoff, organized in the same way. |
| [`docs`](docs) | The [coverage map](docs/COVERAGE.md) and the list of [errata and deviations](docs/ERRATA-AND-DEVIATIONS.md). |
| [`paper`](paper) | The paper. It has its own [license](paper/README.md). |

The objects of the paper are defined from scratch on top of Mathlib: the fermionic Fock space of the torus, the Hamiltonian and its unitary group, annihilation operators and occupation numbers, density matrices, local Gibbs states through their quadratic forms, and canonical and grand-canonical states. The spectral theorem and trace-class operators come from Tau Ceti.

The proofs in `lean/NYMomentum/Lib` are ordered by topic:

| Directory | Topic |
|---|---|
| `A`, `B`, `C` | the Hamiltonian and the propagator; Fock space and occupation numbers; forms, operators `K_n` and traces |
| `D`, `G` | analytic functions, jets and the uniqueness property of Section 4.1; fixed volume and fixed time (Sections 2 and 3) |
| `H` | two times and the covering argument (Section 4) |
| `E`, `F`, `Shared` | the thermodynamic limit (Section 5) |
| `L`, `K`, `M` | homogeneous Gibbs states; local Gibbs states (Section 6); examples and Remark 6.3 |
| `I`, `J`, `N` | the free gas; tails, potentials and examples; the current (Section 7) |

In the comments, "tex 1417" or a range such as "(2264-2292)" are lines of the TeX file of the paper.

## Errata and deviations

See the [full list](docs/ERRATA-AND-DEVIATIONS.md).

| Source | Errata | Deviations |
|---|---|---|
| The paper | 0 | 12 in statements, 27 in proofs |
| Nachtergaele and Yau, p. 20 | 1 (in the high-frequency property, the only one examined) | 3 in statements |

- No erratum was found in the paper, and none of its statements was weakened.
- The largest difference in a proof concerns Remark 6.3. The paper uses invariance of domain, the formal proof uses convexity.
- On p. 20, Nachtergaele and Yau construct a cutoff $\varphi_M$ and list two properties of it. One part of the first is the high-frequency bound $|\hat\varphi_M(p)|\le e^{-M^2}$ for $|p|\ge2M$. It is proved here that this bound holds for large $M$ if $\hat h_M(p)=\chi(p/M)$ with a fixed smooth profile $\chi$, and that it can fail for a steeper $\hat h_M$ which the construction also allows. The other properties stated there were not examined. This is a remark on one step of a construction and no refutation of their theorem on the Euler equations, which is conditional. The paper is not affected.

## Building and checking

With [elan](https://github.com/leanprover/elan) installed:

```bash
cd lean
lake exe cache get
lake build
```

This downloads Mathlib in compiled form and compiles the needed part of Tau Ceti and the project. The following checks are also run by the workflows in this repository.

```bash
python3 scripts/check-sources.py   # a quick check of the text: no sorry, and NYComparator repeats the statements of the library
lake build NYComparator
python3 scripts/check-axioms.py    # the axioms of every theorem
scripts/verify-comparator.sh       # lake comparator with all kernels of the toolchain (Linux, needs bubblewrap)
```

`lake comparator` checks that the theorems in `Solution.lean` have the statements in `Challenge.lean`, including all definitions behind them, and has the proofs checked by Lean's kernel and by the independent kernels that come with the toolchain. Whether a statement expresses the claim in the paper is a separate question, which only a reader can decide. The comments in the Challenge files and the coverage map are meant to help with it.

## Use of AI

The title page of the paper says that OpenAI's ChatGPT wrote it under the direction of Matthew Rosenzweig. The Lean code and the documentation in this repository were written by AI agents (Claude Opus 5.6 in Claude Code), also under his direction. The statements were compared with the paper by other instances of the same model, which had not written them, and were then fixed before the proofs were written. This is not a review by independent human experts. The proofs do not rest on trust in the model, since Lean's kernel checks them.

## License

Copyright 2026 Matthew Rosenzweig. The Lean code, the scripts and the documentation are licensed under the [Apache License 2.0](LICENSE). The TeX file and the PDF in [`paper`](paper) are not covered by it. Their license on Hexagon is [HEX NOAI 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib-no-ai-training/1.0/). This license and an additional permission for the Palomar registry are described in [`paper/README.md`](paper/README.md). Neither permits the training of AI models.

The project contains no code from other projects. It depends on Tau Ceti and Mathlib and on the packages which they use (Batteries, Aesop, Qq, ProofWidgets, Plausible, ImportGraph, LeanSearchClient), all under the Apache License 2.0, and on lean4-cli (MIT). They are downloaded by the build and not contained in this repository.
