# Polynomial diameter in the alternating groups

[**The proof with exponent 221**](diameter221/notes/alternating-diameter-221.pdf) · [From 75,000 to 221](diameter221/notes/from-75000-to-221.pdf) · [Lean theorem](diameter221/Improved/Main.lean#L107-L113) · [Verification](diameter221/audit/README.md)

For every natural number $n$ and every generating subset $S$ of the alternating group $A_n$, the undirected Cayley diameter satisfies

$$
\mathrm{diam}\,\mathrm{Cay}(A_n,S) \le C_0 n^{221}.
$$

The same absolute constant $C_0$ works for every $n$ and $S$. Each even permutation is a product of at most $C_0 n^{221}$ elements of $S \cup S^{-1}$. The proof gives no practical numerical value for $C_0$. There is no restriction on the size of $S$ or on the cycle types of its elements.

## Where to start

The [six-page guide](diameter221/notes/from-75000-to-221.pdf) explains the savings over the previous exponent. The [full account](diameter221/notes/alternating-diameter-221.pdf) puts the end of the proof first. Pages 1–2 explain how the estimates combine. Pages 6–8 give the new Section 4, and pages 22–31 construct the initial probability law on tuples. Both [LaTeX sources](diameter221/notes) are included.

The new proof keeps the middle of Adam Thomas’s permutation argument. Section 4 uses a trace estimate from [Anthropic's note 000196](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter) to mix more letters each time the word length doubles. This allows the middle argument to stop at a much smaller volume. The [proof map](diameter221/audit/README.md#from-the-reading-copy-to-lean) links each stage to its Lean declaration.

| Result | Lean statement | Assumptions |
| --- | --- | --- |
| Diameter and word length, exponent 221 | [`alternating_diameter_sharp`](diameter221/Improved/Main.lean#L107-L113) | Any generating set |
| Diameter and word length, exponent 250 | [`alternating_diameter`](diameter221/Improved/Main.lean#L100-L106) | Any generating set |
| [Section 4 on its own](section-four/README.md) | [`section_four_uniform`](section-four/SectionFour.lean#L108-L122) | An initial tuple law and a lower bound on log volume |

The full proof uses the [finite simple group growth theorem](https://github.com/seaneberhard/finitary-gromov-lean/blob/069ef8c1b3e02d17b861e7c13d0e0d0b7aee2318/powergap/PowerGap/Main.lean) with exponent $49/19$ to start the argument. [`Bridge.lean`](diameter221/Bridge.lean) imports its proof. The [axiom report](diameter221/audit/check.txt) for the diameter theorems lists only `propext`, `Classical.choice` and `Quot.sound`.

## Build and verify

With Git and elan installed, run the following from the repository root for the [full proof](diameter221/README.md) in Lean 4.36.0.

```sh
(cd diameter221 && bash verify.sh)
```

The script checks the hashes, builds the project, compares the theorem and dependency reports and runs a fresh kernel replay. To build the proof alone, run `(cd diameter221 && lake build Diameter)`. The first build needs access to the pinned dependencies unless they are cached.

To check the [Section 4 estimate](section-four/README.md) with mathlib as the only direct dependency, run

```sh
(cd section-four && bash verify.sh)
```

The two directories are independent Lean projects. The 96 supporting Lean files in `section-four/` are identical to the corresponding files in `diameter221/`. The standalone project can be checked without either growth package.

## Earlier proofs

The [original argument](notes/from-growth-to-polynomial-diameter.pdf) ([LaTeX](notes/from-growth-to-polynomial-diameter.tex)) and [numerical supplement](explicit/note/explicit-exponent.pdf) ([LaTeX](explicit/note/explicit-exponent.tex)) remain available with their original build instructions.

The earlier [explicit proof](explicit/README.md) gives exponent 75,000 in [`Babai.alternating_powergap`](explicit/Bridge.lean). Its conditional version explains why any uniform growth exponent above two makes the radius for the initial volume subpolynomial in $n$. See the [Lean 4.36.0 instructions](explicit/README.md#reproducing-the-checks) and [axiom report](explicit/Bridge.report).

### Original proof

The project at the repository root gives an absolute natural number $C$ with diameter at most $n^C$ and a corresponding word bound. It includes its own proof of growth.

| Step | Formal statement |
| --- | --- |
| The volume of one ball suffices | [`Babai.alternating_volume_reduction`](Reduction/Volume.lean) |
| Involution and its centraliser | [`Babai.Alt.Seed.Shortfall.half`](Reduction/Transpositions/Failure.lean) |
| Growth in a nonabelian simple group | [`Babai.simple_proper`](Radius/Induction.lean) |
| Specialisation to all generating sets and degrees | [`Babai.alternating_all`](Radius/Alt.lean) |

The original proof uses Adam Thomas's permutation argument with a classification-free initialisation. Its growth argument combines the Eberhard–Manners covariance and commutator estimates with Thomas's determinant idea and minimisation over generating sets at a fixed radius. The included Vtlean extracts retain their original namespaces.

Use Lean 4.34.0-rc1 as specified in [lean-toolchain](lean-toolchain). The [Lake manifest](lake-manifest.json) pins mathlib and its dependencies. From the repository root on a system with elan, Bash and GNU coreutils, run

```sh
lake exe cache get
bash scripts/check-involutions.sh
```

The first command can be skipped if the dependencies are already compiled. The script checks the file hashes, builds `Reduction` and `Radius`, compares the endpoint and dependency reports with the recorded versions, then replays `Radius` with `leanchecker --fresh`. It writes new output to `local-results/`. To build without the audit, run `lake build`.

## Verification records for the original proof

The 74 original library files contain 34,155 lines including comments and blank lines. The [source checksums](audit/sources.txt) cover those files, both inspection scripts, and the three toolchain and project configuration files. The root [SHA256SUMS](SHA256SUMS) covers all tracked files except itself, including both Lean 4.36 projects and their own checksum files.

* [Endpoint reports](audit/endpoints.log) list the types and axioms of sixteen results. The main theorem uses `propext`, `Classical.choice` and `Quot.sound`.
* [Proof dependencies](audit/dependencies.tsv) record 4,370 local declarations, including 3,540 theorems in 71 modules, in the proof of `Babai.alternating_all`.
* The archived [build log](audit/lake.log) and [fresh replay log](audit/fresh.log) come from the clean verification run of these proof sources on 16 December 2026.
