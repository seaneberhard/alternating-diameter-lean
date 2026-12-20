# Polynomial diameter in the alternating groups

[Main argument (24 pages)](notes/from-growth-to-polynomial-diameter.pdf) · [LaTeX source](notes/from-growth-to-polynomial-diameter.tex) · [Original Lean theorem](Radius/Alt.lean)

[Explicit exponent (9 pages)](explicit/note/explicit-exponent.pdf) · [Supplement source](explicit/note/explicit-exponent.tex) · [Numerical Lean theorem](explicit/Bridge.lean)

For every natural number *n* and every generating subset $S$ of Alt(*n*), the undirected Cayley diameter is at most

$$
C_0 n^{75{,}000}.
$$

The constant $C_0$ is absolute. Each element has a word of at most this length in $S$ and its inverses. There is no restriction on the size of $S$. The proof requires no assumption on generator weights.

[**The numerical proof**](explicit/README.md) uses the finite simple group growth bound at exponent $49/19$. For any uniform exponent above two, the radius needed to supply the initial volume is subpolynomial in *n*. The growth coefficient and growth exponent enter only through the prefactor. [`Babai.alternating_powergap`](explicit/Bridge.lean) imports the growth certificate and has no unproved growth hypothesis. Its [axiom report](explicit/Bridge.report) lists only `propext`, `Classical.choice` and `Quot.sound`.

The original proof, [`Babai.alternating_all`](Radius/Alt.lean), gives an absolute natural number $C$ with diameter at most $n^C$ and a corresponding word bound. It includes its own proof of growth.

## Where to start

Pages 1–2 of the main argument state the growth assumption and explain how the word-length estimates fit together. Some intermediate constructions and numerical constants differ between the two accounts.

| Step | Formal statement |
| --- | --- |
| The volume of one ball suffices | [`Babai.alternating_volume_reduction`](Reduction/Volume.lean) |
| Involution and its centraliser | [`Babai.Alt.Seed.Shortfall.half`](Reduction/Transpositions/Failure.lean) |
| Growth in a nonabelian simple group | [`Babai.simple_proper`](Radius/Induction.lean) |
| Specialisation to all generating sets and degrees | [`Babai.alternating_all`](Radius/Alt.lean) |

The original proof uses Adam Thomas's permutation argument with a classification-free initialisation. Its growth argument combines the Eberhard–Manners covariance and commutator estimates with Thomas's determinant idea and minimisation over generating sets at a fixed radius. The included Vtlean extracts retain their original namespaces.

## Build and verify

The two proofs have separate toolchains. For the explicit exponent, follow the [Lean 4.36.0 instructions](explicit/README.md#reproducing-the-checks). The checker stages a temporary copy of the original modules and applies the compatibility and parameter changes there.

### Original proof

Use Lean 4.34.0-rc1 as specified in [lean-toolchain](lean-toolchain). The [Lake manifest](lake-manifest.json) pins mathlib and its dependencies. From the repository root on a system with elan, Bash and GNU coreutils, run

```sh
lake exe cache get
bash scripts/check-involutions.sh
```

The first command can be skipped if the dependencies are already compiled. The script checks the file hashes, builds `Reduction` and `Radius`, compares the endpoint and dependency reports with the recorded versions, then replays `Radius` with `leanchecker --fresh`. It writes new output to `local-results/`. To build without the audit, run `lake build`.

## Verification records for the original proof

The 74 original library files contain 34,155 lines including comments and blank lines. The [source checksums](audit/sources.txt) cover those files, both inspection scripts, and the three toolchain and project configuration files. [SHA256SUMS](SHA256SUMS) covers all tracked files except itself.

* [Endpoint reports](audit/endpoints.log) list the types and axioms of sixteen results. The main theorem uses `propext`, `Classical.choice` and `Quot.sound`.
* [Proof dependencies](audit/dependencies.tsv) record 4,370 local declarations, including 3,540 theorems in 71 modules, in the proof of `Babai.alternating_all`.
* The archived [build log](audit/lake.log) and [fresh replay log](audit/fresh.log) come from the clean verification run of these proof sources on 16 December 2026.
