# Dyadic slope estimates in Lean

Finite-horizon results from Sections 2–4 of *Two thresholds for packing dimensions of projections of graphs*. All declarations are in the `Packing` namespace.

## Replay

Use Lean **4.37.1** and compiled mathlib **`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`**, with its dependencies in the same `.lake/packages` directory. Set `PROJECT_ROOT` to the absolute path of that project and run

```sh
./replay.sh "$PROJECT_ROOT/.lake/packages"
```

The script uses the pinned elan installation or the executable specified by `LEAN_BIN`. It checks all local modules sequentially in a fresh temporary directory with `-j1 -DwarningAsError=true` and removes the build afterwards. It makes no downloads. The caller supplies the specified mathlib revision. The main proofs print their axiom dependencies, limited to `propext`, `Classical.choice` and `Quot.sound`.

## Model and hypotheses

`Dyadic.lean` and `Martingale.lean` use Lebesgue integration over the unit interval. The prefix is $D_i(x)=\lfloor 2^i x\rfloor$. The slope $S_i$ is the difference of the endpoint values of $F$ divided by the cell width. Lean takes $F:\mathbb R\to\mathbb R$ for convenient evaluation. Only its restriction to $[0,1]$ matters to the integrals. Pointwise estimates use $0<x<1$.

A Boolean test on each cell starts at level 1. The stopped slope $T$ includes the increment into the first failing cell and freezes there. For measurable $E\subseteq[0,1]$, `densityTest E` accepts cells of relative density at least $|E|/2$. All stopping estimates allow arbitrary prefix tests. `slopes_fair` and `stopped_slopes_fair` prove cancellation against every prefix function by pairing sibling cells.

The square-function estimates use the terminal-scale hypothesis `Modulus F M A`, with $A=C\Phi(M)$ in (1). For $x,y\in[0,1]$ at distance at most $2^{-M}$ this says $2^M|F(x)-F(y)|\le A$. Estimates integrating interpolation errors also assume continuity on $[0,1]$.

## Checked results

**Section 2.** `SlopeChange.lean` proves the tangent remainder inequality for $\phi(x)=|x|-\ln(1+|x|)$. For $d(s,t)=|t-s|/(1+|s|)$ and $V_i=\mathbb E\phi(T_i)$, `stopped_change` gives $\mathbb E\phi(d(T_i,T_j))\le V_j-V_i$ for $i\le j$. In particular $V$ is nondecreasing.

**Section 3, Case I.** For any tolerance $r>0$ and threshold $\delta>0$, `stopped_maximal` in `Maximal.lean` bounds $\delta\,\mathbb P(\max_{i\le k\le j}d(T_i,T_k)\ge\delta)$ by $r+(1+r)(V_j-V_i)/r$.

**Section 3, Case II.** A start in $[i,j)$ is marked if some forward interval ending by $j$ has average $d(T_k,T_{k+1})$ above $\delta$. In `Variation.lean`, `Fair.mark_bound` bounds $\delta$ times the expected count by $(j-i)r+(1+r)(V_j-V_i)/r$. In `Unmarked.lean`, `live_unmarked_error` proves the finite error estimate at an unmarked start $n$ surviving to $N=n+\ell$, with the modulus cap $A$ at $N$.

$$
2^n|F-L_n|\le (1+|S_n|)\sum_{k<\ell}2^{-k-1}e^{k\delta}(k+1)\delta+2^{-\ell}A.
$$

**Section 4.** `stopped_square_function` and `square_function` in `SquareFunction.lean` give the two bounds below. Writing $e_i=2^i(F-L_i)$, the proof sums $2e_i^2\le e_{i+1}^2+(S_{i+1}-S_i)^2$ from `Interpolation.lean` and uses the exact martingale energy identity.

$$
\sum_{i<M}\mathbb E[(T_{i+1}-T_i)^2]\le A^2,\qquad
\sum_{i<M}\mathbb E[e_i^2]\le 2A^2.
$$

For an event $B$ of positive probability and $u>0$, `bad_starts_bound` in `BadStarts.lean` bounds $\sum_{i<M}\mathbb P(|e_i|>u\mid B)$ by $2A^2/(u^2\mathbb P(B))$.

In `Survival.lean`, `surviving_slopes` proves the stopping step toward (4). Let $B$ mean survival through $M$ with every slope from $m$ through $M$ at least $b$ in the direction of $S_m$, where $b=h/2\ge 0$. Tracking the excess over $b$ gives

$$
\mathbb E[|S_m|\mathbf 1_{\tau>m}]
\le b+A\big(\mathbb P(m<\tau\le M)+\mathbb P(B)\big).
$$

## Remaining scope

The persistence probability is retained explicitly. Bounding it by entropy, proving (3), the positive-measure infinite-survival argument and summation over good scales remain outside these proofs. The digit construction and the paper's dimension theorems are also outside scope.

[Replay transcript](audit.txt) · Developed and checked with OpenAI Codex under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
