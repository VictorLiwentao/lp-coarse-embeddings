# A sharp obstruction to coarse embeddings of $L_p$ into $\ell_p$ above two

Wentao Li · December 29, 2026

[**Paper**](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Proof guide and checks](VERIFICATION.md) · [BibTeX](citation.bib) · [Versions](#versions)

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

## Reproduce

```sh
python3 verify.py
```

The verifier checks file hashes, runs exact finite tests and rebuilds the PDF in a temporary directory. The general theorems have written proofs. This repository contains no Lean formalization.

## Versions

| Manuscript | Contents |
| :--- | :--- |
| [December 25 draft](https://github.com/VictorLiwentao/math/blob/03b13befa4c88fd19394358d61105d89391989ea/docs/research-notes/lp-separation/paper.pdf) | Sign-array argument and sharp separation bound |
| [December 29 archive edition](https://github.com/VictorLiwentao/math/tree/804a07995a7abb056bd653d0f52bec2808c969b2/docs/research-notes/lp-separation) | Earlier text, Gaussian alternative and related papers |
| [December 29 standalone revision](paper/paper.pdf) | Expanded proof, sign-array diagram, explicit width selection and comparison with Broadbent |

Wentao Li initiated the investigation. ChatGPT (OpenAI) developed the argument and drafted the manuscript. OpenAI Codex revised the exposition and checked the finite identities.
