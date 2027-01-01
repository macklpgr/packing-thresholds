# Two thresholds for packing dimensions of projections of graphs

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.0.1](https://github.com/macklpgr/packing-thresholds/releases/tag/v1.0.1)

We determine how much packing dimension can be lost when a continuous graph over a set of positive length is projected in different directions. Two series associated with the modulus of continuity distinguish three regimes. In the first, at most one direction loses dimension. In the second, the losses sum to at most one and every such profile can be realized on a full-measure set. In the third, for any finite list of at least three distinct rational slopes, the smallest possible maximum packing dimension equals the finite projection exponent. A continuous graph attains it on a full-measure input set. We also realize spatially varying losses in the middle regime.

## Changes since [v1.0.0](https://github.com/macklpgr/packing-thresholds/releases/tag/v1.0.0)

Clarified the connection with earlier arithmetic-pattern results. Expanded the stopped-martingale, simultaneous frequency and local-dimension arguments.

## Scope and verification

For a prescribed local profile, one full-measure input set works for every direction. On any positive-measure subset of that full-measure set where the prescribed loss in direction $t$ is constant, say $c$, the projected Hausdorff and packing dimensions both equal $1-c$. The null set for the local dimension of the projected measure may depend on $t$.

Cowen-Breen, Karangozishvili, Varadarajan and Wang relate unrestricted arithmetic patterns to the same finite exponent in [Theorem 3.12](https://arxiv.org/pdf/2011.07056#page=13). Section 1 gives the change of variables. The companion [information dimension paper](https://github.com/macklpgr/smooth-sum-difference) uses the same digit lemma.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Additional Lean checks

Lean checks the finite dyadic stopping argument, square-function and interpolation bounds, and the mark and failure counts. The extension below supplies the digit construction and part of the dimension argument. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

For at least three distinct rational slopes in the summable regime, Lean proves the minimum in Theorem 1(3) for positive-length input sets and the bound $d(T)≤1-3/(3r-1)$, with $r$ slopes. The lower bound requires rational slopes. The finite exponent bound also holds for arbitrary real slopes. The proof uses the countable-cover definition of packing dimension. Full-measure continuous attainment, the divergent regimes and the local dimension theorem remain outside Lean.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the arguments and wrote this preprint under Mack Grenfell’s direction. Gemini Neon reviewed an earlier draft. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/packing-thresholds/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0.

The [Lean code](lean/LICENSE) is available under MIT.
