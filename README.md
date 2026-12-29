# A sharp obstruction to coarse embeddings of $L_p$ into $\ell_p$ above two

Wentao Li · December 29, 2026

[**Paper**](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [**Lean coverage**](LEAN.md) · [Proof guide and checks](VERIFICATION.md) · [BibTeX](citation.bib) · [Versions](#versions)

**Can $L_p[0,1]$ embed coarsely into $\ell_p$ when $p>2$?** Theorem A gives a negative answer to [Albiac and Baudier, Question 6.5](https://arxiv.org/pdf/1206.3774v2#page=24) and [Baudier and Lancien, Problem 24](https://arxiv.org/pdf/2512.00817v1#page=222).

For every map $F:L_p[0,1]\to\ell_p$ and every $t>0$,

$$
\inf_{\|x-y\|_p=t}\|F(x)-F(y)\|_p
\ \le\
\inf_{r>0}\ \sup_{\|x-y\|_p\le r}\|F(x)-F(y)\|_p .
$$

The right side records the oscillation of the map at arbitrarily small scales. The bound on the left holds even for arbitrarily large prescribed distances. The coefficient one is sharp.

## Reading the paper

| Question | Argument |
| :--- | :--- |
| Why does an exact distance matter? | [Theorem A](paper/paper.pdf#page=1) applies to arbitrary maps, including discontinuous ones. |
| Why use a signed quadratic form? | [Lemma 2.1](paper/paper.pdf#page=4) preserves an arbitrarily small relative separation gap. |
| How do the two random changes work? | [Figure 1 and Lemma 3.1](paper/paper.pdf#page=5) compare fixed-count flips with the same flips followed by a row negation. |
| Where is the sequence target essential? | [Proposition 5.1](paper/paper.pdf#page=7) chooses widths so that image increments fit into successive coordinate blocks. |
| What if the target has a Hilbert summand? | [Theorem C](paper/paper.pdf#page=9) also excludes coarse embeddings into $\ell_p\oplus\ell_2$. |

**Related work.** [Jim Broadbent, Theorem 1](https://hexagonmath.org/2612.09355v1) also rules out the coarse embedding. He obtains a factor of two for bornologous maps from $\ell_p(\ell_r)$ for every $1\le r<p$. [Theorem B](paper/paper.pdf#page=2) gives the sharp factor one when $r=2$ and extends to a range of target exponents. The [proof guide](VERIFICATION.md) spells out the range.

## Lean verification

**[Theorem A](LpCoarse.lean#L63) is proved in Lean 4.** For every finite $p>2$ and every map from real $L_p[0,1]$ into $\ell_p$, the proof bounds the infimum on each exact sphere, rules out both kinds of embedding and exhibits a sharpness witness.

[Theorem B(i)](LpCoarse.lean#L47) is also formalized for $q>2$ and $p>4-4/q$, including sharpness on both sources. [Theorem B(ii)](LpCoarse/FunctionBound.lean#L96) covers $L_q[0,1]$ for $1\le q<p$ with [sharpness](LpCoarse/FunctionSharpness.lean#L77).

[Theorem C](LpCoarse/DirectSum.lean#L73) rules out coarse and uniform embeddings into the product with the maximum metric. The [sharp bound with a Hilbert summand](LpCoarse/HilbertSum.lean#L100) uses the $q$-sum norm. The distinction matters because equivalent norms preserve embeddability but can change the optimal constant.

[Paper-to-Lean guide](LEAN.md) · [Axiom audit](Audit.lean)

## Reproduce

```sh
python3 verify.py
lake exe cache get
lake build
lake env lean Audit.lean
```

The Python script checks the file hashes, finite calculations and PDF rebuild. The Lake commands use the pinned Lean 4.35.0 and mathlib dependencies to build the formalization and print the axiom report.

## Versions

| Manuscript | Contents |
| :--- | :--- |
| [December 25 draft](https://github.com/VictorLiwentao/math/blob/03b13befa4c88fd19394358d61105d89391989ea/docs/research-notes/lp-separation/paper.pdf) | Sign-array argument and sharp separation bound |
| [December 29 archive edition](https://github.com/VictorLiwentao/math/tree/804a07995a7abb056bd653d0f52bec2808c969b2/docs/research-notes/lp-separation) | Earlier text, Gaussian alternative and related papers |
| [December 29 standalone revision](https://github.com/VictorLiwentao/lp-coarse-embeddings/blob/e7955592c75bad29c04f7d3cee38cabc96abb7f4/paper/paper.pdf) | Expanded proof, sign-array diagram, explicit width selection and comparison with Broadbent |
| [December 29 edition with Lean links](https://github.com/VictorLiwentao/lp-coarse-embeddings/blob/f66cc80f51582068fedbbd7e0cd3ae4e7691daf8/paper/paper.pdf) | Checked lemmas and explicit hypotheses for Theorem A |
| [December 29 edition with complete Theorem A](https://github.com/VictorLiwentao/lp-coarse-embeddings/blob/1d6f4ef4321e867c798fee3283016daa2876b6dc/paper/paper.pdf) | [Verified proof](https://github.com/VictorLiwentao/lp-coarse-embeddings/commit/c8427f5de20dfaea79e116028899f2611cfa1314), sequence targets in Theorem B and the three constructions in Section 8 |
| [December 29, Theorems A–C](paper/paper.pdf) | [Function-space targets](LpCoarse/FunctionBound.lean), [direct sums](LpCoarse/DirectSum.lean) and [sharp Hilbert bound](LpCoarse/HilbertSum.lean) |

Wentao Li initiated the investigation. ChatGPT (OpenAI) developed the argument and drafted the manuscript. OpenAI Codex revised the exposition and checked the finite identities. OpenAI Codex agents developed the Lean formalization.
