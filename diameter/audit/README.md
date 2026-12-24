# Checking the diameter proof

The [reading copy](../notes/alternating-diameter.pdf) explains the qualitative argument. The [exponent calculation](../notes/exponent.md) is a separate guide to the estimates that enter the formal theorem.

## From the reading copy to Lean

All paths below are relative to the project root. The code has several intermediate results with stronger quantitative conclusions than the corresponding assertions in the reading copy. Some of the simpler proofs in the text follow a different route. The numerical certificate applies to the stated diameter theorem. It does not certify every variant of the lemmas in the exposition.

| Topic in the paper | Where to start in Lean |
| --- | --- |
| Statement, word metrics and inputs | [`Improved/Main`](../Improved/Main.lean), [`Bridge`](../Bridge.lean), [`Reduction/Radii`](../Reduction/Radii.lean) |
| §1. Reduction to growth and uniformity | [`Improved/Window`](../Improved/Window.lean), [`Improved/Account`](../Improved/Account.lean), [`Quantitative/Account`](../Quantitative/Account.lean) |
| §2. Transport from volume | [`Improved/Local`](../Improved/Local.lean), [`Improved/Buffered`](../Improved/Buffered.lean) |
| §3. Increasing tuple levels with traces | [`Improved/WideTrace`](../Improved/WideTrace.lean), [`Improved/FastTrace`](../Improved/FastTrace.lean), [`Improved/Factor`](../Improved/Factor.lean), [`Improved/FastEnd`](../Improved/FastEnd.lean) |
| [Additional step from two letters to three](../notes/two-letters.pdf) | [Choosing the scales](../Improved/FindSets.lean), [controlling the lists of images](../Improved/SquareStep.lean), [combining the lists](../Improved/Amplify.lean), [forcing fixed points](../Improved/ProfileEnd.lean), [expansion on triples](../Improved/TwoToThree.lean) |
| Additional step from three letters to four | [`Improved/LinkedSets`](../Improved/LinkedSets.lean), [`Improved/PairedCounts`](../Improved/PairedCounts.lean), [`Improved/SharedTrials`](../Improved/SharedTrials.lean), [`Improved/FourRadius`](../Improved/FourRadius.lean) |
| §4. Initial blocks and the transition to the starting level | [`Improved/Block`](../Improved/Block.lean), [`Improved/Boot`](../Improved/Boot.lean), [`Improved/FinalJump`](../Improved/FinalJump.lean), [`Improved/FromGrowth`](../Improved/FromGrowth.lean) |
| §5. The middle range | [`Improved/Moving`](../Improved/Moving.lean), [`Improved/PriceLogs`](../Improved/PriceLogs.lean), [`Sharp`](../Sharp.lean) |
| §6. Many fixed points | [`Improved/Trio`](../Improved/Trio.lean), [`Improved/EdgePins`](../Improved/EdgePins.lean), [`Improved/Branch`](../Improved/Branch.lean), [`Quantitative/Broad`](../Quantitative/Broad.lean), [`Improved/Route`](../Improved/Route.lean) |
| §7. Powers and centralisers | [`Improved/Stat`](../Improved/Stat.lean), [`Improved/Tilt`](../Improved/Tilt.lean), [`Improved/Lucky`](../Improved/Lucky.lean), [`Improved/Decode`](../Improved/Decode.lean), [`Improved/Powers`](../Improved/Powers.lean), [`Improved/RootCount`](../Improved/RootCount.lean), [`Improved/SignalCost`](../Improved/SignalCost.lean), [`Improved/Choice`](../Improved/Choice.lean), [`Improved/Cover`](../Improved/Cover.lean) |
| §8. The prediction list | [`Improved/Packets`](../Improved/Packets.lean), [`Improved/Success`](../Improved/Success.lean), [`Quantitative/WideForecast`](../Quantitative/WideForecast.lean) |
| §9. Suffix spreading | [`Improved/Tax`](../Improved/Tax.lean), [`Improved/AtomCollision`](../Improved/AtomCollision.lean), [`Quantitative/Multiscale`](../Quantitative/Multiscale.lean) |
| §10. Combining the estimates | [`Improved/OneFace`](../Improved/OneFace.lean), [`Improved/DenseBill`](../Improved/DenseBill.lean), [`Improved/Scales`](../Improved/Scales.lean), [`Improved/Bill`](../Improved/Bill.lean), [`Improved/Promotion`](../Improved/Promotion.lean) |
| All degrees and signed words | [`Improved/Seed`](../Improved/Seed.lean) |

The historical name `section_four_fast` refers to Section 4 of the earlier argument. In this version, the large-volume exit uses the material of Sections 2 and 3. It assumes a law on $\lceil(1000\log n)^2\rceil$ letters at radius $r\ge1$, logarithmic volume at least $n^{10^{-7}}$ and generation. For sufficiently large degrees it gives diameter at most $n^{18}r$, uniformly in the radius and generating set. The [main proof](../Improved/FromGrowth.lean) uses a different choice of the exit threshold.

## Verification

[`verify.sh`](../verify.sh) checks the [file hashes](../SHA256SUMS), runs `lake build Diameter`, regenerates both reports, compares them byte for byte with the copies here, and runs a fresh replay. It writes new reports under `.lake/diameter-audit/`. For edits to the proof use the individual commands in the [README](../README.md), since the archived hashes refer to this version only.

* [`Check.lean`](../Check.lean) prints the endpoint types and invokes `#print axioms`. See [`check.txt`](check.txt).
* [`Inspect.lean`](Inspect.lean) follows dependencies in the types and values of all declarations reachable from each conclusion. It rejects unsafe and partial declarations and any axiom other than `propext`, `Classical.choice` and `Quot.sound`. It requires the imported growth certificate to occur in both diameter proofs. It also checks that the separate volume exit uses no declarations from either growth package.
* The first three lines of [`dependencies.tsv`](dependencies.tsv) report the dependency counts. The totals include the transitive dependencies from Lean and mathlib. The local counts include the adapted trace library. The remaining rows list the local declarations used by the three proofs, with module, kind, source range and direct dependencies. Generated declarations may have source line zero. The [complete table](dependencies-full.tsv.gz) also lists all declarations used from the two growth packages. The verification script compares the full decompressed table and the local extract with the output of `Inspect.lean`.
* [`kernel-replay.txt`](kernel-replay.txt) records the result of `lake env leanchecker --fresh -v Diameter`. This rechecks the environment using the same Lean kernel implementation. The dependency audit is separate from replay.
* [`counts.txt`](counts.txt) counts source files and physical lines in the local import graph of `Diameter`. It excludes dependencies, `Check.lean` and this directory.

The build used the pinned Lean release with locally cached dependencies. Some upstream and ported modules emit style or import warnings. Endpoint and dependency checks run with warnings treated as errors. The package contains the Lean sources and reports. The local caches and dependency checkouts are excluded.

## Provenance

The permutation argument comes from Adam Thomas, *On the diameter of the alternating groups* (manuscript, 2026). This code builds on [Sean Eberhard’s alternating diameter project](https://github.com/seaneberhard/alternating-diameter-lean/tree/f436a000fb6a4c261b3f9d5cabc6434b48978262/diameter221). The [growth project](https://github.com/seaneberhard/finitary-gromov-lean/tree/859b0cb530eb8241285ecf86e438d71b28d38e0a/powergap) includes work by Sean Eberhard and Freddie Manners and uses [Gupta's growth certificate](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean). The [manifest](../lake-manifest.json) records the revisions.

[Anthropic note 000196](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter) supplies the trace method and the transition from a third of the letters to the whole group. The adapted [GroupDiameter](../GroupDiameter) and [Shared](../Shared) directories carry the [MIT licence](../licenses/Anthropic-MIT.txt). The [upstream hashes](note-196.sha256) and [porting patch](note-196.patch) are retained from the earlier project. The 82 listed originals come from [GroupDiameter](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter) and [Shared](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared). The patch also adds two import files. No patching is required to build the project.
