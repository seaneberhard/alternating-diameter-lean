# Polynomial diameter for alternating groups

**This branch proves exponent 6.22 for diameter and word length.** See the [Lean statements](Six/Main.lean), [proof guide and build instructions](Six/README.md), [dependency check](CheckSix.lean) and [kernel replay](ReplaySix.lean).

[**Short conjugates and short powers in alternating groups**](notes/short-conjugates.pdf) · Theorem 12, pp. 72–77.

Run `lake build Six` from `diameter/` to build the new proof. The [previous bound of 10.76160](Sharper/README.md) is still available. The reading copy, default build and audit below describe the earlier exponent 18.

## The exponent 18 proof

[Reading copy](notes/alternating-diameter.pdf) · [TeX](notes/alternating-diameter.tex) · [Theorems](Improved/Main.lean) · [Proof map](audit/README.md) · [Lean output](audit/check.txt)

For every $n$ and every generating subset $S$ of $A_n$,

$$
 \mathrm{diam}(\mathrm{Cay}(A_n,S))\le C_0 n^{18}.
$$

The graph is undirected. The same absolute natural number $C_0$ works for all degrees and all generating sets. The Lean theorem also gives every even permutation as the product of a list of at most $C_0 n^{18}$ elements of $S \cup S^{-1}$. There is no restriction on generator weights or on the number of generators. The prefactor is existential.

## Reading the proof

Start with the [first two pages](notes/alternating-diameter.pdf) for the full deduction from three intermediate assertions. Page 3 gives the main conditional-mean estimate and a guide to the argument. The paper gives a qualitative version with simpler choices of parameters. Its final page describes what changes in the formal proof. The [separate account of the exponent](notes/exponent.md) explains the numerical choices in Lean. A [ten-page supplement](notes/two-letters.pdf) ([TeX](notes/two-letters.tex)) explains how to start with a law on pairs.

Import `Diameter`. The declarations are in the namespace `Diameter250`, retained from the earlier project.

| Declaration | What Lean proves |
| --- | --- |
| [`alternating_diameter_sharp`](Improved/Main.lean) | Diameter and word bounds with exponent 18 |
| [`alternating_diameter`](Improved/Main.lean) | The earlier conclusion with exponent 250 |
| [`diameter_of_growth`](Improved/FromGrowth.lean) | The deduction of the sharper result from a volume bound at radius $n$ |
| [`section_four_fast`](Improved/FromGrowth.lean) | An $n^{18}$ multiplier at the original volume threshold, independent of both growth packages |

The sharp theorem has no growth or mixing assumptions. [`Bridge.lean`](Bridge.lean) applies the [formal growth theorem](https://github.com/seaneberhard/finitary-gromov-lean/blob/859b0cb530eb8241285ecf86e438d71b28d38e0a/powergap/PowerGap/Main.lean) with exponent $763/263$. All auxiliary measures in the proof are chosen inside word balls.

## Running the checks

From this directory, with Git, elan, Bash and a SHA-256 utility, run

```sh
bash verify.sh
```

For individual checks use

```sh
lake build Diameter
lake env lean -s 65536 -DwarningAsError=true Check.lean
lake env lean -s 65536 -DwarningAsError=true audit/Inspect.lean > audit-local.tsv
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Diameter
```

The qualitative proof works with the earlier $49/19$ growth theorem. The improved numerical estimate uses $763/263$ to shorten the first stage.

The verification script uses gzip and awk to check the full dependency table and its local extract. The [toolchain](lean-toolchain) is Lean 4.36.0. The [manifest](lake-manifest.json) pins the dependencies. An initial build needs access to those repositories unless they are cached locally. `lake exe cache get` can provide the mathlib cache. The two growth packages and compiled objects are external to this archive.

The [checks](audit/README.md) report only `propext`, `Classical.choice` and `Quot.sound`. The [sources](audit/README.md#provenance) include Adam Thomas's permutation argument, the earlier alternating-diameter project, the group growth certificates, and the trace and whole-group methods of Anthropic note 000196. The [MIT licence](licenses/Anthropic-MIT.txt) for the adapted trace library is included.
