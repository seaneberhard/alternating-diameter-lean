# Section 4 on its own

This Lean 4.36.0 project checks the volume-to-diameter estimate on pages 6–8 of *Polynomial diameter for alternating groups*. All the permutation and trace lemmas are included. The only direct package dependency is [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). It does not require a growth package or an earlier diameter bound.

## Statement

Let $S$ generate $A_n$. Write $B_r$ for the ball in $S\cup S^{-1}$ of words of length at most $r$, $E(r)=\log |B_r|$ and $k=\lceil(\log n)^4\rceil$. Suppose $r\ge1$ and there is a probability law on $B_r$ taking each injective ordered $k$-tuple to each other with relative error at most $n^{-10k}$ from uniform. If $E(r)\ge n^\delta$, then

$$
\mathrm{diam}\,\mathrm{Cay}(A_n,S)\le n^{q(a)} r,\qquad
q(a)=\max\{33,\ 1.02+2.87\log(1/a)\}
$$

for $10^{-11}\le a$, $a+2\cdot10^{-12}\le\delta\le10^{-3}$ and all sufficiently large $n$. The degree threshold is uniform in $a,\delta,S,r$. Thus one may take $a=\delta-2\cdot10^{-12}$ when $\delta\ge12\cdot10^{-12}$. The relative error hypothesis concerns an auxiliary law on the ball. No probability measure on the generators is prescribed.

The statements are in [SectionFour.lean](SectionFour.lean), under the namespace `Diameter250`.

| Theorem | $\delta$ | Exponent for the remaining factor |
| --- | ---: | ---: |
| `section_four_uniform` | Variable | $q(a)$ |
| `section_four_by_volume` | Variable | $q(\delta-2\cdot10^{-12})$ |
| `section_four_original` | $10^{-7}$ | $47.3$ |
| `section_four_main` | $10^{-10}$ | $67.2$ |
| `section_four_fixed` | $10^{-3}$ | $33$ |

These are conditional bounds from the radius $r$. The separate full project proves the hypotheses when needed and gives an unconditional diameter exponent of $221$. Its reading copy uses the costs $48,67.5,33$. For the middle line of the table we take $a=98/10^{12}$, slightly larger than the $9/10^{11}$ used in the reading copy.

## How to read the proof

1. Set $t=\lceil n^a\rceil$. In [Improved/Scale.lean](Improved/Scale.lean) the choice leaves room to fix $2t$ letters by pigeonholing. The fixing lemma from [Reduction/Fixing.lean](Reduction/Fixing.lean) yields transport on $t$ letters or an early finish. In [Improved/Exit.lean](Improved/Exit.lean) the passage from volume to a law on $t$ letters costs at most $n^{1.01}$.
2. The law has collision sum at most two. [Improved/Transfer.lean](Improved/Transfer.lean) moves it to the symmetric group, retaining even support. [Improved/Jump.lean](Improved/Jump.lean) chooses a longer tuple, and [Improved/FastTrace.lean](Improved/FastTrace.lean) uses the trace estimate to show that squaring the law mixes this longer tuple. The gain in $\log\log t$ is at least $.242/\log n$ per squaring.
3. [SectionFour.lean](SectionFour.lean) iterates the estimate until one third of the letters are mixed. This uses at most $n^{2.87\log(1/a)}$ copies. A constant number of further copies gives full support on the even permutations by [GroupDiameter/WholeGroup.lean](GroupDiameter/WholeGroup.lean). Absorbing that constant costs another $n^{.01}$ uniformly in $a$. The alternative $n^{33}r$ is the small-support bound used at the first step.

## Verification

Run `bash verify.sh` at the top of the extracted project with elan and Git installed. It checks the hashes, builds the proof, compares the six [theorem and axiom reports](audit/check.txt) and performs a fresh kernel replay. For development the individual commands are

```sh
lake build SectionFour
lake env lean -DwarningAsError=true -s 65536 Check.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v SectionFour
```

The first build needs the pinned mathlib revision and its own dependencies. If they are not already installed, a network connection is needed. The proof uses the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The main definitions are [word balls and volume](Reduction/Balls.lean), [diameter and tuple laws](Reduction/Laws.lean) and [the starting level](Reduction/Radii.lean).

## Provenance

The fixing and transport argument comes from the [earlier diameter project](https://github.com/seaneberhard/alternating-diameter-lean/tree/599bddd849675ca83063bdda63bdf94772f4e11e/explicit). The trace argument and the passage from a third of the letters to the group come from [Anthropic note 000196](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter). The [MIT licence](licenses/Anthropic-MIT.txt), [upstream hashes](audit/note-196.sha256) and [compatibility patch](audit/note-196.patch) for the two trace-library directories are included.

The 96 supporting source files are identical to their counterparts in the full diameter project. The independent entry point contains the iteration from `Improved/FastEnd.lean` with a uniform choice of threshold and the specialisations above. This is a separate project. Use the full archive when checking the unconditional diameter result.
