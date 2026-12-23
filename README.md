# Erdős 675 · Translation properties of arithmetic sets

[![Lean verification](https://github.com/jrusakie/erdos-675/actions/workflows/lean.yml/badge.svg)](https://github.com/jrusakie/erdos-675/actions/workflows/lean.yml)

**Juan Rusakiewicz Serna**  ·  Research drafts, December 2026

[Problem](https://www.erdosproblems.com/675) · [Formal statement](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/675.lean) · [Lean entry points](lean/Check.lean) · [Citation](CITATION.cff)

A positive shift $t$ is an $n$-return for $A$ if $a$ and $a+t$ have the same membership in $A$ for every $1\le a\le n$. The three questions concern different sets. **The full problem remains open.** In particular there is no proof here that the sums of two squares admit returns of every length.

## Papers

### [Nine is sharp for rational Pell identities](675-sharp.pdf) · [LaTeX](675-sharp.tex)

**The longest initial block covered by this method has length nine.** For any positive rational A and D, at least one of the offsets 1, 2, 4, 5, 8, 9 and 10 fails to have a two-square identity for `a + A Y²` on `X² − D Y² = 1`. The construction through nine attains the bound. The proof uses the criterion below, small congruences and complete 2-descent on five elliptic curves. The [finite checks](experiments/sharp.py) reproduce the tables with integer arithmetic. The theorem leaves open returns at individual points and by other constructions.

### [Translations of sums of two squares and sparse changes of prime partitions](675.pdf) · [LaTeX](675.tex)

* **Sums of two squares.** For every positive integer $M$ the block of length nine has arbitrarily large square returns divisible by $M$. The Pell equation $x^2-17y^2=1$ gives $t=36y^2$ along a suitable subsequence. For general $n$, any return satisfies $\log t\ge (0.2877755073\ldots-o(1))n^{2/3}$ by a radial Fourier weight.
* **Prime partitions.** Both sides can have the translation property. More strongly, a permutation of the primes can realize prescribed colours separately at the different positions. It is an involution with arbitrarily sparse support, and changes the count of every prime set in every initial segment by at most one. A consequence approximates the sums of two squares by recurrent sets with the same initial segment and uniformly small relative counting error.

The [Liu note](https://leon2k2k2k.github.io/assets/pdf/erdos/erdos675a.pdf) and [Gupta's notes](https://github.com/mnn31/erdos-notes/tree/6121af6f490d65db87401368c818f36498e15a15/results) precede the obstruction argument. Gupta obtained the exponent $2/3$ and an infinite family for length seven. The affirmative basic partition answer was announced by [Price](https://erdosproblems.ai/wiki/problems/integer_sequences/E0675/claims/2026_07_27_price) and treated separately by [Yu](https://doi.org/10.5281/zenodo.24763438). The elementary Lean construction adapts Yu's averaging argument to two disjoint sets of primes of subpolynomial size.

### [How far can rational identities on Pell conics translate sums of two squares?](675-conic.pdf) · [LaTeX](675-conic.tex)

For positive rational A and D, take the shift `A Y²` on the conic `X² − D Y² = 1`. The paper gives a three-part test for a positive sum of two squares to remain a sum of two squares of rational functions after this shift. The earlier bound of 101 is sharpened to 10 in the paper above. The fraction missed is at least 1/42 − o(1) as the block grows, uniformly in the parameters. This limits the method used for the nine-term returns. Specializing to individual integral points may allow further representations.

For even quartics, at most `N^(3/5 + o(1))` offsets up to N admit a rational identity. Both obstructions persist under odd-degree extensions of the relevant function field.

The finite argument uses three four-position results from [González-Jiménez and Xarles, Proposition 5](https://arxiv.org/abs/1301.5122). The [independent table check](experiments/conic.py) also verifies the valuation pairs and the factor 1/42.

### [Power-free blocks with a prescribed prime position](675-squarefree.pdf) · [LaTeX](675-squarefree.tex)

* A copy of the initial $k$-free word of length $N$ can begin at a prime with $\log t\ll_k N^{1/k}$. The proof uses Gallagher's theorem, including its exceptional-zero term. It extends to words with prescribed removals and a position specified in advance subject to the local conditions in Theorem 4.
* The logarithm of the first occurrence of a typical word has order $N^{1/k}$, also when the copy must include a prime. Here typicality means natural density in the starting point first, followed by the limit in $N$.
* For the initial squarefree word without the prime condition, a squared projection gives $\limsup \log T_2(N)/\sqrt N\le 8\sqrt3/\pi$. A matching lower bound for this specific word remains open.

[Ho](https://boonsuan.github.io/erdos675_squarefree.pdf) proved the lower bound with exponent below $25/72$. [Cheng](https://www.alphaxiv.org/abs/2612.squarefree-arithmetic-progressions-returns.pdf) proved the square-root upper bound on the logarithm for plain squarefree returns and treated prime starts assuming Dirichlet GRH. The proof here for prime starts does not use GRH.

## Scope of the machine checks

Lean 4 and Mathlib are pinned to **v4.34.1**. The declarations use the namespace `Erdos675`.

| Component | Checked in Lean |
| --- | --- |
| [Partition](lean/Erdos675.lean) | The statement of part (ii) in Formal Conjectures, strengthened to both colours. |
| [Rows](lean/Erdos675/Rows.lean) and [transfer](lean/Erdos675/Transfer.lean) | Quantitative sparsity, disjoint supports, simultaneous valuation preservation. |
| [Returns](lean/Erdos675/Returns.lean), [obstruction](lean/Erdos675/Obstruction.lean), [relaxation](lean/Erdos675/Relax.lean) | Infinite square returns through nine, inert prime powers, and recurrence with a sparse tail of conditions removed. |
| [Sharp limit](lean/Erdos675/Sharp.lean) | Reduction of the low cases to five rational point bounds. The descent and the modular sieve are paper proofs with Python checks. |
| [Conic](lean/Erdos675/Conic.lean) | The cutoff at 101 from the square tests and three explicit pattern hypotheses, and the obstruction for each dilation. The function-field criterion and asymptotic estimates are paper proofs. |
| [Finite prime sieve](lean/Erdos675/Prime.lean) | An implication from a Fourier expansion, aggregate error, alignment and mass bounds to a surviving point. Includes the potentially small exceptional factor. |
| [Projection](lean/Erdos675/Moments.lean) | Exact orthogonality and cancellation on the boundary of a family of subsets with a cost cutoff. |

The analytic estimates, the application of the finite sieve to primes, the transposition theorem, the typical-word argument and the asymptotic constants are paper proofs. The Lean project does not assert their full formalization.

## Reproduction

With Lean installed through Elan and Python 3.10 or later, from the repository root run

```sh
(cd lean && lake exe cache get)
bash verify.sh
```

The script executes the [integer and rational checks](experiments/verify.py), builds the library, prints the statements in [Check.lean](lean/Check.lean), restricts the axiom lists to `propext`, `Classical.choice` and `Quot.sound`, and replays the project modules with Lean's checker. To include transitive dependencies in the replay, run `bash verify.sh --fresh`. The additional replay takes longer. The manual [GitHub workflow](.github/workflows/lean.yml) runs the standard checks and a library-wide axiom audit.

Rebuild each paper with Tectonic, for example `tectonic 675-sharp.tex`. The PDFs are included for reading.

## Provenance

OpenAI Codex (GPT-6) assisted with the arguments, code, drafts and verification. These drafts are offered for independent scrutiny. See the references in each paper for the prior work and [NOTICE](lean/NOTICE) for the adapted Formal Conjectures declarations.
