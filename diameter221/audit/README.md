# Checking the diameter proof

The two diameter statements and the replacement for Section 4 are in [Improved/Main.lean](../Improved/Main.lean). Both diameter statements quantify the absolute prefactor before the degree and the generating set. The Section 4 result has an eventual quantifier before the set and the radius.

## Reproduce the checks

From the extracted project root run `bash verify.sh`. The script uses Bash, a SHA-256 utility, Git, and the Lean version in [lean-toolchain](../lean-toolchain). It leaves the new reports in `.lake/diameter-audit/`. The first dependency checkout can take time and requires network access unless the pinned revisions are available locally. For the mathematical checks only, the individual commands are

```sh
lake build Diameter
lake env lean -s 65536 -DwarningAsError=true Check.lean
lake env lean -s 65536 -DwarningAsError=true audit/Inspect.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Diameter
```

* [Check.lean](../Check.lean) prints the three theorem types and asks Lean for the axiom dependencies of eleven results. See [check.txt](check.txt). The only axioms are propositional extensionality, classical choice and quotient soundness.
* [Inspect.lean](Inspect.lean) is a separate audit program. It follows constants in the declarations' types and values, including proof terms and imported libraries. It rejects partial and unsafe declarations and any other axiom. It checks that both diameter results depend on the growth certificate and that the Section 4 proof is independent of both growth packages.
* [dependencies.tsv](dependencies.tsv) starts with one `ROOT` row per result. The count of all declarations includes Lean and mathlib. The local counts include the supplied trace library. A `NODE` row lists the module, declaration, kind, source range and direct dependencies within the project or growth packages. Generated declarations may have line numbers zero. The node rows are combined across the three proofs. The audit scripts are outside the mathematical import graph.
* The fresh replay uses Lean's own kernel to recheck the constants in `Diameter` and all its imports in an initially empty environment. [kernel-replay.txt](kernel-replay.txt) records the outcome. This is a replay with the same kernel implementation. The separate dependency walk checks which constants the conclusions use.
* [SHA256SUMS](../SHA256SUMS) covers the source archive apart from the checksum file itself. It is checked before and after the run. When editing the sources, use the individual commands above to test a changed version.

## What was checked

The proof was built with the pinned Lean compiler using `lake build Diameter` and then replayed using `leanchecker --fresh -v Diameter`. The local modules and the imported PowerGap modules were compiled from source with cached mathlib and GrowthGap dependencies. The theorem reports were checked with warnings as errors. Lake can display separate import and style warnings when building earlier modules.

## What the conclusions use

| Result | All declarations | Local modules | Local declarations | Local theorems | Growth declarations |
| --- | ---: | ---: | ---: | ---: | ---: |
| `section_four_fast` | 63,213 | 80 | 1,894 | 1,645 | 0 |
| `alternating_diameter_sharp` | 84,480 | 178 | 4,644 | 3,861 | 8,232 |
| `alternating_diameter` | 84,480 | 178 | 4,644 | 3,861 | 8,232 |

Each row is the set of constants reached from one conclusion. The columns overlap and the rows should not be added together. The two diameter results enter via the same three ingredients. Only `Later.seed_fast` of the three needs the growth theorem. The standalone `section_four_fast` instead starts with the volume and tuple law as hypotheses. It specialises the same estimates used by `Fast.exits_fast` at a different threshold.

## From the reading copy to Lean

The links below use the declaration ranges in the dependency report. Names without a prefix for the earlier proof or the trace library are in `Diameter250`. The two doubling lemmas are separate results for different ranges of tuple levels.

| Pages | Proof step | Declaration |
| --- | --- | --- |
| 1 | Graph and word bounds for 221 | [`alternating_diameter_sharp`](../Improved/Main.lean#L107-L112) |
| 1 | The requested exponent 250 | [`alternating_diameter`](../Improved/Main.lean#L100-L105) |
| 2 | Combine the three ingredients | [`assemble`](../Improved/Account.lean#L60-L75) |
| 2 | Cost after the initial tuple law | [`after_level`](../Improved/Account.lean#L50-L58) |
| 2 | Bounded degrees and the absolute prefactor | [`uniform_bound`](../Improved/Seed.lean#L22-L59) |
| 4–5 | Transport with the sharper averaging estimate | [`Slices.volume_step`](../Improved/SlicePrice.lean#L74-L90) |
| 6 | Original Section 4 threshold | [`section_four_fast`](../Improved/Main.lean#L19-L33) |
| 6 | From log volume to a law, then to diameter | [`volume_exit`](../Improved/Exit.lean#L81-L96) |
| 7 | Trace comparison for a subgroup on half the coordinates | [`Shuffle.half`](../Improved/Subgroup.lean#L65-L72) |
| 8 | Choice of the polynomial tuple increment | [`Fast.exists_jump`](../Improved/Jump.lean#L66-L118) |
| 8 | Mixing after one doubling | [`Fast.double`](../Improved/FastTrace.lean#L146-L159) |
| 8 | Iteration to a third of the letters | [`Fast.climb`](../Improved/FastEnd.lean#L15-L38) |
| 8 | Fourier remainder | [`GroupDiameter.strong_bound`](../GroupDiameter/Regular.lean#L145-L170) |
| 8 | Uniform distribution up to sign | [`GroupDiameter.third_to_whole_group`](../GroupDiameter/WholeGroup.lean#L96-L114) |
| 8 | Positive mass on the alternating group | [`Fast.end_cost`](../Improved/FastEnd.lean#L69-L98) |
| 9–10 | Many fixed points give log volume or a finish | [`Babai.Alt.tight_volume`](../Quantitative/Surface.lean#L57-L63) |
| 6–10 | Both terminal tests at the new prices | [`Fast.exits_fast`](../Improved/FastEnd.lean#L100-L106) |
| 12 | Divisibility cover of the short periods | [`Cover.cover`](../Improved/Cover.lean#L97-L110) |
| 13–14 | Two local tests on long cycles | [`Code.Draw.decode`](../Improved/Decode.lean#L84-L119) |
| 14 | Counting successful triples | [`Code.Draw.compact`](../Improved/Recovery.lean#L112-L131) |
| 11–15 | One family of short powers | [`powers_50`](../Improved/Powers.lean#L95-L98) |
| 16–21 | The retained increase in tuple level | [`Babai.Alt.tuned_promotes`](../Quantitative/WidePromotion.lean#L176-L188) |
| 2, 15–21 | The intermediate iteration | [`window`](../Improved/Window.lean#L105-L128) |
| 22 | Specialise finite simple group growth | [`Babai.endpoint_growth`](../Bridge.lean#L31-L38) |
| 22 | Supply the initial volume | [`Later.rich_eventually`](../Improved/Main.lean#L36-L51) |
| 25 | Rule out a stable set of suitable size | [`Initial.Diagram.impossible`](../Improved/Impossible.lean#L41-L59) |
| 28 | Follow the rotation of log sizes | [`Initial.Scene.run`](../Improved/Rotation.lean#L72-L80) |
| 22–28 | Reuse a law over consecutive advances | [`Initial.block`](../Improved/Block.lean#L89-L104) |
| 29 | Accumulate costs across blocks | [`Initial.run`](../Improved/Boot.lean#L22-L61) |
| 29 | Last use of volume at logarithmic level | [`Later.finish`](../Improved/FinalJump.lean#L66-L89) |
| 30 | Compare deleting and appending cycles | [`Shuffle.swap_trace`](../Improved/Swap.lean#L67-L106) |
| 31 | Doubling at polylogarithmic levels | [`Shuffle.double`](../Improved/Middle.lean#L144-L157) |
| 31 | The last stretch to the initial law | [`Shuffle.gate_to_start`](../Improved/BridgeBand.lean#L92-L107) |
| 22–31 | The initial law or an early finish | [`Later.seed_fast`](../Improved/Main.lean#L80-L86) |

## Source counts

There are 197 compiled local modules and 38,943 lines in their Lean sources, counting blank lines and comments. [counts.txt](counts.txt) breaks down the 196 modules underneath the one-line `Diameter.lean` entry point. The 71 files of `Improved/` contain 6,912 lines. `Check.lean` adds 19 lines, bringing the total to 38,962 before the optional dependency inspector. The optional inspector adds 83 lines. External growth and mathlib sources are excluded.

## Provenance

The [earlier project at revision 599bddd](https://github.com/seaneberhard/alternating-diameter-lean/tree/599bddd849675ca83063bdda63bdf94772f4e11e) supplied the relevant permutation lemmas. The Lean 4.36 port and numerical changes start from its [explicit proof](https://github.com/seaneberhard/alternating-diameter-lean/tree/599bddd849675ca83063bdda63bdf94772f4e11e/explicit). The older involution induction and diameter endpoints are omitted from this package. The retained lemmas are present as Lean source. The growth proof is imported by [Bridge.lean](../Bridge.lean). See the [manifest](../lake-manifest.json) for all pinned packages.

The two trace-library directories are adapted from [Anthropic revision a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). The [MIT licence](../licenses/Anthropic-MIT.txt) applies to those sources. Their upstream roots are

* [GroupDiameter](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter)
* [Shared](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared)

For comparison only, put the 82 files listed in [note-196.sha256](note-196.sha256) under `GroupDiameter/` and `Shared/` in a **fresh directory**. Use their paths relative to the two roots above. In that directory, with `PROJECT` set to the absolute path of the extracted Lean project, run

```sh
sha256sum -c "$PROJECT/audit/note-196.sha256"
patch -p1 --fuzz=0 < "$PROJECT/audit/note-196.patch"
diff -r GroupDiameter "$PROJECT/GroupDiameter"
diff -r Shared "$PROJECT/Shared"
```

This comparison was performed on the selected upstream sources. All 82 hashes matched and the patched files agreed byte for byte, including the two added import modules. The patch is for inspection only. The project already contains all 84 adapted files.
