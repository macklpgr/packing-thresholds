# Packing thresholds in Lean

All names below are in `Packing`. The main result is `packing_minimum` in
`PackingMinimum.lean`. It proves the minimum and strict inequality in
Theorem 1(3) over **positive-length** input sets.

For a finite set $T$ of at least three distinct real numbers, each rational,
assume $\Phi:\mathbb N\to\mathbb R$ is nondecreasing, $\Phi\ge1$ and
$\sum_n1/\Phi(n)<\infty$. Then

$$
\min_{F,E}\max_{t\in T}\dim_{\rm P}\{F(x)+tx:x\in E\}
=d(T)<1-1/|T|.
$$

Here `attainable` uses measurable $E\subseteq[0,1]$ of positive Lebesgue
measure. `Controlled` asks for a continuous real function on the whole line
and one $C>0$ with $|F(x)-F(y)|\le C\Phi(n)2^{-n}$ whenever
$|x-y|\le 2^{-n}$, including level zero. The constructed function meets
these global bounds. The lower bound allows arbitrary functions, so it
also applies to the paper's interval class. The single initial term in
the series does not affect convergence.

## Definitions and proof

* **Section 1.** `finiteExponent` is the infimum of log ratios for finite
  point sets with more than one distinct first coordinate. `packDim` uses
  the paper's countable-cover characterization. It takes the infimum over
  $b\ge0$ admitting a countable cover where each piece occupies at most
  $C2^{bn}$ signed floor bins at every level $n$, with its own constant.
  This is a definition here. Equivalence to packing measure is outside
  the formalization.
* `simultaneous_ratios` samples one common positive-outer-measure piece
  for any finite rational list and strict dimension bounds.
  `packing_projection_lower` requires a nonempty finite set of rational slopes and nonzero
  outer measure in $[0,1]$. For arbitrary real slopes with $r=|T|\ge3$,
  `strict_cloud` uses $2^{3r-1}$ inputs and at most $2^{3r-4}$ outputs per
  slope. This gives `exponent_bound`, $d(T)\le1-3/(3r-1)$.
* **Section 6.** `full_digits` proves Lemma 2 for every nonempty finite
  integer list and positive slack. A random dilation hits at least
  $B/12$ digits. Integer translates fill the radix. `complete_cloud`
  bounds the two rounding corrections and accounts for resetting zero.
* **Section 7.** `RadixPath.projection_box` counts projected endpoints and
  nearby dyadic bins for mixed radices. `radix_attainment` gives a measurable
  graph for integer slopes on every positive-outer-measure subset of
  $[0,1)$. For continuity, `RadixPath.weighted_schedule` makes
  $\sum_j b_j/\Phi(j)$ finite. `RadixPath.trim` removes short strips at
  digit boundaries. `extend_modulus` extends from the retained set, and
  `continuous_attainment` clears rational denominators.

The continuous construction proves positive length only. Full-length
attainment under (1), the paper's exceptional-cell interpolation, the
divergent regimes and the local dimension theorem remain outside these
modules.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
