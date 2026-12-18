# Polynomial diameter in the alternating groups

[Reading copy (24-page PDF)](notes/from-growth-to-polynomial-diameter.pdf) · [LaTeX source](notes/from-growth-to-polynomial-diameter.tex) · [Main Lean theorem](Radius/Alt.lean)

This private project formalises Babai's conjecture for the alternating groups. The theorem `Babai.alternating_all` gives an absolute natural number $C$ such that for every $n$ and every generating subset $S$ of $\operatorname{Alt}(n)$, the undirected Cayley diameter is at most $n^C$. It also gives the existence of a word of length at most $n^C$ in $S$ and its inverses for every element. There is no restriction on the size of $S$.

## Where to start

Pages 1–2 of the reading copy state the growth assumption and explain how the word-length estimates fit together. The Lean proof also proves the growth theorem. Some intermediate constructions and numerical constants differ between the two accounts.

| Step | Formal statement |
| --- | --- |
| The volume of one ball suffices | [`Babai.alternating_volume_reduction`](Reduction/Volume.lean) |
| Involution and its centraliser | [`Babai.Alt.Seed.Shortfall.half`](Reduction/Transpositions/Failure.lean) |
| Growth in a nonabelian simple group | [`Babai.simple_proper`](Radius/Induction.lean) |
| Specialisation to all generating sets and degrees | [`Babai.alternating_all`](Radius/Alt.lean) |

The proof uses Adam Thomas's permutation argument with a classification-free initialisation. Its growth argument combines the Eberhard–Manners covariance and commutator estimates with Thomas's determinant idea and minimisation over generating sets at a fixed radius. The included Vtlean extracts retain their original namespaces.

## Build and verify

Use Lean 4.34.0-rc1 as specified in [lean-toolchain](lean-toolchain). The [Lake manifest](lake-manifest.json) pins mathlib and its dependencies. From the repository root on a system with elan, Bash and GNU coreutils, run

```sh
lake exe cache get
bash scripts/check-involutions.sh
```

The first command can be skipped if the dependencies are already compiled. The script checks the file hashes, builds `Reduction` and `Radius`, compares the endpoint and dependency reports with the recorded versions, then replays `Radius` with `leanchecker --fresh`. It writes new output to `local-results/`. To build without the audit, run `lake build`.

## Verification records

The 74 library files contain 34,155 lines including comments and blank lines. The [source checksums](audit/sources.txt) cover those files, both inspection scripts, and the three toolchain and project configuration files. [SHA256SUMS](SHA256SUMS) covers all tracked files except itself.

* [Endpoint reports](audit/endpoints.log) list the types and axioms of sixteen results. The main theorem uses `propext`, `Classical.choice` and `Quot.sound`.
* [Proof dependencies](audit/dependencies.tsv) record 4,370 local declarations, including 3,540 theorems in 71 modules, in the proof of `Babai.alternating_all`.
* The archived [build log](audit/lake.log) and [fresh replay log](audit/fresh.log) come from the clean verification run of these proof sources on 16 December 2026.
