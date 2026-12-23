# Polynomial diameter for alternating groups

[Changes in six pages](notes/from-75000-to-221.pdf) · [Reading copy](notes/alternating-diameter-221.pdf) · [LaTeX](notes/alternating-diameter-221.tex) · [Main theorems](Improved/Main.lean) · [Proof map](audit/README.md#from-the-reading-copy-to-lean) · [Lean output](audit/check.txt)

For every degree $n$ and every generating subset $S$ of the alternating group $A_n$,

$$
\mathrm{diam}\,\mathrm{Cay}(A_n,S) \le C_0 n^{221}.
$$

There is one absolute natural number $C_0$ for all $n$ and $S$. The graph is undirected. The theorem also gives, for each $g$ in $A_n$, a list of at most $C_0 n^{221}$ elements of $S \cup S^{-1}$ with product $g$. There is no restriction on the size of $S$. The proof uses auxiliary probability measures supported on short words, with no assumption on weights for the original generators.

## Lean statements

The project uses Lean 4.36.0. Import `Diameter`. In the namespace `Diameter250` the main results are

| Result | Conclusion |
| --- | --- |
| [`alternating_diameter_sharp`](Improved/Main.lean) | Both diameter and word bounds with exponent 221 |
| [`alternating_diameter`](Improved/Main.lean) | Both bounds with exponent 250 |
| [`section_four_fast`](Improved/Main.lean) | At the original volume threshold, a remaining radius multiplier of at most $n^{48}$ |

In the last row, take $L=\log n$, $k_0=\lceil L^4\rceil$, and let $B_r$ be the ball of radius $r$ in the symmetrised generators, with identity allowed. For all sufficiently large $n$, suppose $r\ge1$, $\log |B_r|\ge n^{10^{-7}}$, and $B_r$ supports a law acting uniformly on ordered injective $k_0$-tuples up to relative error $n^{-10k_0}$. Then the diameter is at most $n^{48}r$. The degree threshold is uniform in the radius and the generating set.

The [dependency audit](audit/README.md#what-the-conclusions-use) finds no growth declarations in the Section 4 proof. The diameter theorems have no volume, mixing or growth assumptions. [`Bridge.lean`](Bridge.lean) applies the [finite simple group growth certificate](https://github.com/seaneberhard/finitary-gromov-lean/blob/069ef8c1b3e02d17b861e7c13d0e0d0b7aee2318/powergap/PowerGap/Main.lean) with exponent $49/19$. The first two pages of the reading copy explain the deduction and the exponent. The new Section 4 starts on page 6.

## Accounting for the exponent

The proof uses a smaller volume threshold $n^{10^{-10}}$ for the main argument. This costs more to finish but makes the intermediate steps much cheaper.

| Pages | Contribution to the exponent | Lean entry point |
| --- | ---: | --- |
| 22–31 | 91.35 for the initial law | [`Later.seed_fast`](Improved/Main.lean) |
| 11–15 | 60 to choose one family of powers | [`powers_50`](Improved/Powers.lean) |
| 2, 15–21 | 2.106 for growth and level increases, plus 0.01 for the last step | [`after_level`](Improved/Account.lean) |
| 6–10 | 67.5 for the two ways to finish | [`Fast.exits_fast`](Improved/FastEnd.lean) |

The sum is $220.966$. [`assemble`](Improved/Account.lean) rounds up for the integral exponent. [`uniform_bound`](Improved/Seed.lean) handles the bounded degrees, including degree zero. It gives an existential prefactor from a uniform threshold. The project does not compute a usable numerical value of $C_0$.

## Build and check

Unpack the archive and enter the directory containing `lakefile.toml`. With elan and Git installed, run

```sh
lake build Diameter
lake env lean -s 65536 -DwarningAsError=true Check.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Diameter
```

The first build needs access to the pinned dependencies unless they are already present. `lake exe cache get` can supply the mathlib cache. The two growth packages are Git dependencies. Their sources and build products are outside this archive. The trace library is included as source, with its [changes](audit/note-196.patch) and [licence](licenses/Anthropic-MIT.txt).

For an end-to-end check on a Unix-like system, run `bash verify.sh`. It checks the archived file hashes, builds the project, compares the theorem reports, inspects the proof dependencies and runs the fresh kernel replay. [Verification notes](audit/README.md) explain what was tested and how to read the reports. The only axioms printed for both diameter bounds and the Section 4 theorem are `propext`, `Classical.choice` and `Quot.sound`.

## Sources and changes

* The earlier [alternating diameter project](https://github.com/seaneberhard/alternating-diameter-lean/tree/599bddd849675ca83063bdda63bdf94772f4e11e) formalises the permutation argument of Adam Thomas and refinements by Sean Eberhard. This package retains the middle argument and its quantitative estimates, along with the transport and small-support tools. It supplies a different initialisation, a shorter choice of powers and a new proof of the volume exit.
* The trace method and the passage from mixing on a third of the letters to the group come from [Anthropic note 000196](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter). The new code in [`Improved/`](Improved) treats polynomial and polylogarithmic tuple levels separately. At the smaller levels it uses a subgroup with independent rotations of equal-length cycles to control rounding.
* The [growth project](https://github.com/seaneberhard/finitary-gromov-lean/tree/069ef8c1b3e02d17b861e7c13d0e0d0b7aee2318/powergap) includes work on growth by Eberhard and Manners and depends on [Gupta's growth certificate](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean). The [manifest](lake-manifest.json) records the exact revisions.

The source guide on page 32 of the reading copy gives the detailed references. Both PDFs have [editable sources](notes) that compile with two runs of pdfLaTeX. The supplied PDFs use separately typeset running heads.
