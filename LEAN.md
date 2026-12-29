# Lean 4 companion to the sign-array argument

**[Theorem A](LpCoarse.lean#L63) is proved in Lean 4.** For every finite $p>2$ and every map from real $L_p[0,1]$ into $\ell_p$, the proof bounds the infimum on each exact sphere, rules out both kinds of embedding and exhibits a sharpness witness.

[Theorem B(i)](LpCoarse.lean#L47) is also formalized for $q>2$ and $p>4-4/q$, including sharpness on both sources. [Theorem B(ii)](LpCoarse/FunctionBound.lean#L96) covers $L_q[0,1]$ for $1\le q<p$ with [sharpness](LpCoarse/FunctionSharpness.lean#L77).

[Theorem C](LpCoarse/DirectSum.lean#L73) rules out coarse and uniform embeddings into the product with the maximum metric. The [sharp bound with a Hilbert summand](LpCoarse/HilbertSum.lean#L100) uses the $q$-sum norm. The distinction matters because equivalent norms preserve embeddability but can change the optimal constant.

The exponent in Lean is an extended nonnegative real. Since the real value of infinity is zero in mathlib, the strict inequality on the real value enforces finiteness. See [sharpness on the mixed space](LpCoarse.lean#L84) and [on the interval](LpCoarse/Sharpness.lean#L100).

## Build and inspect

The [toolchain](lean-toolchain) selects Lean 4.35.0. The [Lake manifest](lake-manifest.json) locks mathlib to [56a0058](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0c1679). From the repository root, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command fetches precompiled mathlib artifacts. [Audit.lean](Audit.lean) requests the kernel axiom dependencies for the project declarations. The audit prints the full type of the main theorem. The only axioms used are propext, Classical.choice and Quot.sound.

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

## How the three inputs are obtained

The [conditional reduction](LpCoarse.lean#L34) isolates each step. All three inputs are constructed in the proof of [Theorem A](LpCoarse.lean#L63).

1. **The signed model.** [Hats](LpCoarse/Hats.lean) and [one annulus](LpCoarse/Layer.lean) interpolate coordinate vectors and translated kernel samples on a common mesh. [Dyadic scales](LpCoarse/Dyadic.lean) and [summation](LpCoarse/ScaleSum.lean) give relative error at every distance. [Hölder's inequality](LpCoarse/SequenceModel.lean) controls the lift to sequences. The [symmetric cross form](LpCoarse/SignedApproximation.lean#L83) produces the signed approximation for every $q>2$.
2. **Centers for every prefix.** [A diagonal limit](LpCoarse/CenterLimit.lean) is chosen simultaneously for all previous widths and signs at each stage of the [backward construction](LpCoarse/CenterTower.lean). The widths are part of the state. [Replacing a column](LpCoarse/CenterGeometry.lean) gives uniform increments. [Swapping independent columns](LpCoarse/CenterMeans.lean) and [integrating the suffix](LpCoarse/CenterSuffix.lean) identify the finite averages. The [projection estimate](LpCoarse/CenterConditional.lean) and [assembly](LpCoarse/CenterConstruction.lean#L81) give the required estimates before the final widths are selected.
3. **The source isometry.** [Gaussian rows](LpCoarse/GaussianRows.lean) give a real linear isometry from each Hilbert row into a function space. An independent geometric row index joins them with the correct weights. A [measure-preserving map](LpCoarse/MixedIsometry.lean#L178) realizes that law on the unit interval. Pullback preserves the norm. This realizes the same row construction as Section 1 without a choice of explicit interval endpoints.

## Theorems B(ii) and C

| Claim | Mixed source | Interval source |
| --- | --- | --- |
| Function target, $1\le q<p$ | [Bound](LpCoarse/FunctionBound.lean#L88) · [Sharpness](LpCoarse/FunctionSharpness.lean#L88) | [Bound](LpCoarse/FunctionBound.lean#L96) · [Sharpness](LpCoarse/FunctionSharpness.lean#L77) |
| Product with the maximum metric | [Nonembedding](LpCoarse/DirectSum.lean#L34) | [Nonembedding](LpCoarse/DirectSum.lean#L73) |
| Special case $\ell_p\times\ell_2$ | [Nonembedding](LpCoarse/DirectHilbert.lean#L40) | [Nonembedding](LpCoarse/DirectHilbert.lean#L44) |
| Hilbert summand in the $q$-sum norm | [Bound](LpCoarse/HilbertSum.lean#L44) · [Sharpness](LpCoarse/HilbertSharpness.lean#L42) | [Bound](LpCoarse/HilbertSum.lean#L100) · [Sharpness](LpCoarse/HilbertSharpness.lean#L57) |

The [common test](LpCoarse/CommonObstruction.lean#L35) uses the same sign pairs in both components. For the sharp assertion, [Gaussian vectors](LpCoarse/GaussianKernel.lean#L77) represent each finite Gaussian kernel by a Gram matrix. Applying the signed estimate after the [polynomial approximation](LpCoarse/GaussianWalsh.lean) supplies the Hilbert cost without any assumption of separability. The formal Hilbert-space statements require only a real inner product space.

## Proof conventions

Randomness in the finite argument means a sum over a finite type. A fixed template of minus signs is shuffled by an independent uniform permutation in each entry. A transposition cancels the contribution from mismatched signs. Averaging over possible partners of a position gives the required lower bound on mismatch probability. Tensorization uses the product deficit directly, avoiding a separate character row count.

In the Lean parameter choice, $R$ is a free scale. There are $\lceil R^p\rceil$ rows and $\lceil R^2\rceil$ columns. The flip fraction is a reciprocal integer and $S$ is four times the squared row norm. These choices permit exact normalization at the prescribed distance. The moment interpolation in Section 4 uses a split at $R^{2/q}$.

The Lean files were developed with OpenAI Codex for this manuscript. The [paper](paper/paper.tex) and [proof guide](VERIFICATION.md) provide the references, prior work and independent finite checks.
