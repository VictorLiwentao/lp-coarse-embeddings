# Lean 4 companion to the sign-array argument

This is a partial formalization of Wentao Li’s [December 29 standalone manuscript](paper/paper.tex). Lean checks the sharpness example, the fixed-size Walsh comparison, the array geometry, the parameter choices, finite-projection concentration, the selection of widths and the final reduction. **The obstruction in Theorem A remains conditional in Lean.** The [paper](paper/paper.pdf) contains the written arguments for the outstanding steps.

## Build and inspect

The [toolchain](lean-toolchain) selects Lean 4.35.0. The [Lake manifest](lake-manifest.json) locks mathlib to [56a0058](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0c1679). From the repository root, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command fetches precompiled mathlib artifacts. [Audit.lean](Audit.lean) requests the kernel axiom dependencies for the project declarations. Mathematical hypotheses are explicit arguments of the theorems. Inspect the statements in [LpCoarse.lean](LpCoarse.lean) alongside the axiom report. The absence of extra axioms does not discharge the hypotheses of a conditional result.

## What Lean proves

All names below are in the `LpCoarse` namespace.

| Argument | Lean statement | Scope |
| --- | --- | --- |
| Coefficients and consequences | [`obstruction_iff`, `no_coarse`, `no_uniform`, `transfer`](LpCoarse/Coefficients.lean) | Extended nonnegative real infima and suprema. The exact-sphere inequality is equivalent to excluding a strict two-scale gap. It excludes both kinds of embedding and transfers along an isometry. |
| Sharpness | [`unitLp_sharpness`](LpCoarse/Sharpness.lean) | On real $L_p[0,1]$ there exists a map to real $\ell_q$ with $\kappa=\kappa_{\rm ex}=\omega=2^{1/q}$ for every $1\le p,q<\infty$. The proof uses a countable small-diameter partition and coordinate vectors, following [Rosendal, Example 10](https://doi.org/10.5802/crmath.522). |
| Walsh expansion | [`parseval`, `spectral`, `walsh`](LpCoarse/Walsh.lean) | Orthogonality, Parseval, the difference multiplier and comparison for a bounded quadratic form of either sign. |
| Fixed counts | [`one_entry`](LpCoarse/FixedSize.lean), [`damping`, `fixedSizeWalsh`](LpCoarse/Arrays.lean) | Lemma 3.1 for arbitrary finite row and column types, varying even widths, and prescribed minus-sign counts. The common probability denominator is cleared. |
| Array geometry | [`near_distance`, `far_distance`](LpCoarse/Geometry.lean) | Exact distance identities in mathlib’s nested sequence space $\ell_p(\ell_2)$. A column’s coordinate addresses are independent of all widths. |
| Scales | [`normalize_far`, `normalize_near`, `tests_of_blocks`](LpCoarse/Scales.lean) | Choose the normalization and flip fraction, then obtain finite tests given the block estimate. |
| Concentration | [`poincare`, `hamming_concentration`](LpCoarse/Concentration.lean) | For weighted Hamming distance to a set of density at least $\theta$, the squared mean times $\theta$ is at most $\frac14\sum_i c_i^2$, with $c_i$ the coordinate weights. This is an independent ingredient of Section 5. |
| Finite projections | [`compact_projection`](LpCoarse/Projection.lean), [`future_moment`](LpCoarse/Future.lean), [`projected_future`](LpCoarse/Conditional.lean) | A finite cover, concentration and recentering give the moment bound around the actual conditional mean. The proof allows arbitrary frozen prefixes. An estimate on the conditional means then gives a bound for a fixed projection of the difference from the prefix center. |
| Successive coordinate blocks | [`select_widths`, `choose_blocks`, `successive_blocks`, `blocks_of_centers`](LpCoarse/Blocks.lean) | From the prefix-center estimates, Lean chooses compatible widths using iterated eventuality filters, controls the tails, sums over finite coordinate sets and passes to the full sequence norm. |
| Forcing and contradiction | [`forced`, `obstruction_of_estimates`, `diagonal_gap`](LpCoarse/Forcing.lean) | The signed comparison, the centered moment estimate and $p>4-4/q$ give the obstruction under the stated analytic inputs. Lean proves the strict exponent gap for $q=p>2$. |

## Remaining inputs to Theorem A

[`mixed_of_estimates`](LpCoarse.lean) takes two analytic hypotheses on the mixed sequence space. [`unitLp_of_estimates`](LpCoarse.lean) also takes the isometry in item 3 and applies the prefix-center estimates to the restricted map. Its conclusion includes the bound at each exact distance and both nonembedding claims.

1. [`SignedApproximation`](LpCoarse/Forcing.lean) requires a Hilbert-valued representation of the target at every relative tolerance, with a bounded signed quadratic form and the centered difference bound from Section 2. Construction of the scalar approximation and passage to the sequence space remain open in Lean.
2. [`CenterEstimates`](LpCoarse/Blocks.lean) asks for width subsequences and prefix centers with prescribed endpoints, a finite range over each fixed prefix, bounded increments and a uniform eventual bound on each finite projection. The reduction takes these data as input. Separately, [`projected_future`](LpCoarse/Conditional.lean) establishes the required type of projection bound given bounded images, sufficiently large future widths, prefix invariance and an estimate on the conditional averages. Constructing the centers by simultaneous subsequences, bounding their increments and identifying the iterated conditional means with those centers remain open in Lean.
3. An isometry $\ell_p(\ell_2)\to L_p[0,1]$ is an explicit parameter. The disjoint-interval Gaussian construction in Section 1 is outside this development.

The function-space target case of Theorem B and the direct-sum targets of Theorem C are outside this formalization.

## Proof conventions

Randomness in the finite argument means a sum over a finite type. A fixed template of minus signs is shuffled by an independent uniform permutation in each entry. A transposition cancels the contribution from mismatched signs. Averaging over possible partners of a position gives the required lower bound on mismatch probability. Tensorization uses the product deficit directly, avoiding a separate character row count.

In the Lean parameter choice, $R$ is a free scale. There are $\lceil R^p\rceil$ rows and $\lceil R^2\rceil$ columns. The flip fraction is a reciprocal integer and $S$ is four times the squared row norm. These choices permit exact normalization at the prescribed distance. The moment interpolation in Section 4 uses a split at $R^{2/q}$.

The Lean files were developed with OpenAI Codex for this manuscript. The [paper](paper/paper.tex) and [proof guide](VERIFICATION.md) provide the references, prior work and independent finite checks.
