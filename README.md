# Polynomial diameter in the alternating groups

The bounds below are uniform over every generating set of the alternating group, with each generator and its inverse costing one letter. The same bounds apply to word length and to diameter. The implicit constant is absolute in each row.

| Exponent | Status | Where to read it |
| --- | --- | --- |
| **4.798** | Complete Lean proof for every generating set, including the growth theorem | [Reading copy](below-five/verified/Reading.pdf) · [Lean theorems](below-five/verified/Diameter.lean) · [Build and verification](below-five/verified/) · [Proof guide](below-five/verified/Guide.md) |
| **4.582** | Proposed bound from the 4.59 paper and a supplement. Selected lemmas are formalized. The arithmetic has separate checks. | [Working paper](below-five/alternating-diameter.pdf) · [Mixing by degree](below-five/mixing-by-degree/study-twist71.pdf) · [Proof guide and checks](below-five/) · [Lean coverage](below-five/lean/) |
| **6.22** | Complete Lean theorem on Adam Thomas’s `adam/faster-diameter` branch | [Reading copy](https://github.com/seaneberhard/alternating-diameter-lean/blob/68f4ee8c7e0fc3012fe56fd63432316b473a3ac4/diameter/notes/short-conjugates.pdf) · [Lean theorem](https://github.com/seaneberhard/alternating-diameter-lean/blob/68f4ee8c7e0fc3012fe56fd63432316b473a3ac4/diameter/Six/Main.lean) · [Build guide](https://github.com/seaneberhard/alternating-diameter-lean/blob/68f4ee8c7e0fc3012fe56fd63432316b473a3ac4/diameter/Six/README.md) |
| **18** | Complete Lean theorem built by the default project in `diameter/` | [Reading copy](diameter/notes/alternating-diameter.pdf) · [Lean theorem](diameter/Improved/Main.lean) · [Audit](diameter/audit/README.md) |

## The exponent 18 proof

[**Read the proof**](diameter/notes/alternating-diameter.pdf) · [LaTeX](diameter/notes/alternating-diameter.tex) · [How the exponent is obtained](diameter/notes/exponent.md) · [Lean theorem](diameter/Improved/Main.lean) · [Verification](diameter/audit/README.md)

For every natural number $n$ and every generating set $S$ of the alternating group $A_n$, the undirected Cayley diameter satisfies

$$
\mathrm{diam}(\mathrm{Cay}(A_n,S)) \le C_0 n^{18}.
$$

The constant $C_0$ is absolute. Every even permutation is a product of at most $C_0 n^{18}$ elements of $S \cup S^{-1}$. There is no restriction on the number of generators or their cycle types. The proof gives no practical value for $C_0$.

### Where to start

The [reading copy](diameter/notes/alternating-diameter.pdf) explains why a polynomial bound holds. Pages 1–2 give the deduction from three intermediate results. Page 3 gives a guide to the main argument. The [numerical note](diameter/notes/exponent.md) explains the choices that lead to exponent 18 in Lean. The supplementary argument [Starting with two letters](diameter/notes/two-letters.pdf) ([TeX](diameter/notes/two-letters.tex)) explains the saving in the first step.

The strategy of tracking both ball growth and the number of letters we can move almost uniformly is due to Adam Thomas. The proof also uses the trace method of [Anthropic's note 000196](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter). The [proof map](diameter/audit/README.md#from-the-reading-copy-to-lean) relates the sections to the Lean files and explains which variants the certificate uses.

The Lean proof applies the [finite simple group growth theorem](https://github.com/seaneberhard/finitary-gromov-lean/blob/859b0cb530eb8241285ecf86e438d71b28d38e0a/powergap/PowerGap/Main.lean) with exponent $763/263$. The [bridge](diameter/Bridge.lean) imports its proof. The final [diameter and word theorem](diameter/Improved/Main.lean) has no growth or mixing assumptions. The [axiom report](diameter/audit/check.txt) lists only `propext`, `Classical.choice` and `Quot.sound`.

### Build and verify

The [exponent 18 Lean project](diameter/README.md) is in `diameter/`. With Git, elan, Bash and a SHA-256 utility installed, run the following from the repository root.

```sh
(cd diameter && bash verify.sh)
```

To build the proof alone, run `(cd diameter && lake build Diameter)`. The first build requires access to the pinned dependencies unless they are cached. The verification script checks the file hashes, builds the project, compares the theorem and dependency reports and runs a fresh kernel replay.

## Earlier proofs

The previous versions of the [exponent 18 project](diameter) can be found in its [commit history](https://github.com/seaneberhard/alternating-diameter-lean/commits/main/diameter).

The [exponent 221 project](diameter221/README.md), its [reading copy](diameter221/notes/alternating-diameter-221.pdf) and the [six-page guide](diameter221/notes/from-75000-to-221.pdf) remain available. Run `(cd diameter221 && bash verify.sh)` to check that version. Its [standalone Section 4 estimate](section-four/README.md) can be checked with `(cd section-four && bash verify.sh)`, with mathlib as the only direct dependency.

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

The 74 original library files contain 34,155 lines including comments and blank lines. The [source checksums](audit/sources.txt) cover those files, both inspection scripts, and the three toolchain and project configuration files. The root [SHA256SUMS](SHA256SUMS) covers all tracked files except itself, including the Lean 4.36 projects and their own checksum files.

* [Endpoint reports](audit/endpoints.log) list the types and axioms of sixteen results. The main theorem uses `propext`, `Classical.choice` and `Quot.sound`.
* [Proof dependencies](audit/dependencies.tsv) record 4,370 local declarations, including 3,540 theorems in 71 modules, in the proof of `Babai.alternating_all`.
* The archived [build log](audit/lake.log) and [fresh replay log](audit/fresh.log) come from the clean verification run of these proof sources on 16 December 2026.
