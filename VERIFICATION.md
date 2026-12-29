# Checking the coarse embedding argument

[Manuscript](paper/paper.pdf) · [Source](paper/paper.tex) · [Project](README.md)

## The statement

[Question 6.5](https://arxiv.org/pdf/1206.3774v2#page=24) and [Problem 24](https://arxiv.org/pdf/2512.00817v1#page=222) allow any upper control finite on bounded intervals and any lower control tending to infinity. [Theorem A](paper/paper.pdf#page=1) excludes even this combination. The proof needs only one exact distance whose images are uniformly farther apart than the limiting small-scale oscillation.

## Proof dependencies

1. **Restriction to a subspace.** The normalized Gaussian construction in [Section 1.1](paper/paper.pdf#page=2) embeds $\ell_p(\ell_2)$ isometrically into $L_p[0,1]$. Restriction reduces the small-scale supremum and increases the infimum on a fixed sphere. Thus proving the inequality on this subspace suffices.
2. **A relative error.** [Lemma 2.1](paper/paper.pdf#page=4) represents the distance cost to within an arbitrarily small relative error. Subtracting the vector at zero ensures square summability over dyadic scales. The form can have both signs. Apply the Walsh estimate to the difference of the two costs before taking absolute values.
3. **An exact sphere.** In [Figure 1](paper/paper.pdf#page=5), each entry has an even width. A character with odd parity on a row meets some entry in a proper nonempty subset. Pairing a coordinate inside with one outside gives the decay in Lemma 3.1. The radius in [Section 4](paper/paper.pdf#page=6) uses the complementary flip fraction on the negated row. There is no perturbation of the prescribed distance.
4. **One simultaneous choice of widths.** Fix the row count before taking limits. In [Section 5.1](paper/paper.pdf#page=7), first send the last width to infinity, then the preceding ones. A common subsequence for all prefixes preserves single-column bounds. [Section 5.2](paper/paper.pdf#page=7) uses concentration only on a fixed finite projection. Finally [Section 5.3](paper/paper.pdf#page=8) chooses actual widths in forward order. The slack at each step is at most $\eta/k$, so the total loss is at most $\eta$. The resulting estimate holds on one finite array.
5. **Exponents.** With $k=\lceil R^2\rceil$ the bounds imply $R^p\le C R^{4-4/q}$. For $q=p$ the difference of the exponents is $(p-2)^2/p$. This is strictly positive for $p>2$ and vanishes at the Hilbert endpoint.
6. **Direct sums.** [Theorem C](paper/paper.pdf#page=9) compares the two component costs on the same pairs. In the Hilbert summand the polynomial approximation is on a fixed bounded distance interval. Its coefficients and the approximation tolerance are fixed before increasing the row count.

## Scope and closely related work

- [Broadbent, Theorem 1](https://hexagonmath.org/2612.09355v1) gives the same qualitative conclusion for $L_p\to\ell_p$. On $\ell_p(\ell_r)$ his estimate has factor two for $1\le r<p$. The shared case $r=2$ has optimal factor one here. The two papers use different arguments.
- [Albiac and Baudier, Question 6.4](https://arxiv.org/pdf/1206.3774v2#page=24) concerns $2<p<q$. For $2<p<4$ this argument covers $q<4/(4-p)$ and gives no conclusion at or beyond the threshold. It covers every finite $q>p$ for $p\ge4$.
- The [Gaussian subspace paper](https://github.com/VictorLiwentao/math/blob/415f0943db712f538914619116619e05c3237cab/docs/research-notes/uniform-rigidity/paper.pdf) gives a different implication. Section 7 explains how to deduce nonembeddability from it. The sign-array proof is independent of that paper.

## Lean verification

**[Theorem A](LpCoarse.lean#L63) is proved in Lean 4.** For every finite $p>2$ and every map from real $L_p[0,1]$ into $\ell_p$, the proof bounds the infimum on each exact sphere, rules out both kinds of embedding and exhibits a sharpness witness.

[Theorem B(i)](LpCoarse.lean#L47) is also formalized for $q>2$ and $p>4-4/q$, including sharpness on both sources. [Theorem B(ii)](LpCoarse/FunctionBound.lean#L96) covers $L_q[0,1]$ for $1\le q<p$ with [sharpness](LpCoarse/FunctionSharpness.lean#L77).

[Theorem C](LpCoarse/DirectSum.lean#L73) rules out coarse and uniform embeddings into the product with the maximum metric. The [sharp bound with a Hilbert summand](LpCoarse/HilbertSum.lean#L100) uses the $q$-sum norm. The distinction matters because equivalent norms preserve embeddability but can change the optimal constant.

[Paper-to-Lean guide](LEAN.md) · [Axiom audit](Audit.lean)

## Finite checks

[geometry.py](checks/geometry.py) makes 4,284 exact comparisons of the row-distance formula at three even exponents and 4,896 checks of the dyadic interpolation identity and its error bound. It includes the widths from Figure 1. The interpolation tests use rational coordinates and integer exponents.

[walsh.py](checks/walsh.py) enumerates 30,948 single-entry cases and 126,056 array multipliers grouped by subset size. For an indefinite quadratic form it obtains $22529/512$ both by direct averaging and by Walsh expansion. All arithmetic in these checks is exact. The limiting argument in Section 5 remains a mathematical proof on paper.

## Rebuild and compare

Use Python 3.10 or newer and pdfLaTeX with the recommended fonts, Latin Modern, LaTeX extras and TikZ. All diagrams are part of the TeX source. The Python scripts use only the standard library.

```sh
python3 verify.py
```

This verifies [SHA256SUMS](SHA256SUMS), runs the finite checks, compares their [recorded output](checks/expected.txt), and compiles the paper three times in a clean directory with shell escape disabled. It checks references, citation coverage and overfull boxes, then compares the PDF byte for byte. The reference build used pdfTeX 1.40.26 (TeX Live 2025/dev on Debian). Other TeX distributions can produce different bytes.

- `python3 verify.py --checks-only` checks the files and finite computations without TeX.
- `python3 verify.py --build local.pdf` builds a separate PDF at a new path for comparison.

See [the Lean guide](LEAN.md) for the separate proof build and dependency checks.
