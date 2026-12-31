# Alternating group diameter below five

For every generating set of the alternating group on $n$ letters, the undirected Cayley diameter is at most $C n^{4.798}$ for one absolute constant $C$. Every element has a word of that length or shorter in the given generators and their inverses. The exponent is an exact rational. For all sufficiently large degrees the coefficient is one. The argument gives no useful numerical value of the constant for small degrees.

[Diameter.lean](Diameter.lean) gives the two unconditional theorems `alternating_diameter` and `alternating_diameter_eventually`. The three inputs to [sub_five_of_growth](OrbitPins/Diameter.lean) are discharged in Lean by `DirectGrowth.wordInput`, `DirectGrowth.strongInput` and `DirectGrowth.normalInput`. These use [finitary-gromov-lean](https://github.com/seaneberhard/finitary-gromov-lean/tree/611c4f294055034aa5809372280baa459969198e/powergap) at exponents 3.75 and 3.999, including the normal-series conclusion for finite groups with small growth.

The [reading copy](Reading.pdf) presents the main argument in nine pages followed by four short appendices on the vector and tuple estimates.

## The argument in Lean

1. [Residual/Obstruction](Residual/Obstruction.lean) converts a large diameter into simultaneous restrictions on one displacement function. A short permutation of order greater than the degree would already be a contradiction. The main problem is to exclude all the cases where such a permutation is unavailable.
2. [Intersections/Result](Intersections/Result.lean) uses successive pinning and changes of the block action to obtain two commuting normal closures with controlled orbits. [NoAbelian/Result](NoAbelian/Result.lean) provides an order bound and excludes a small abelian normal subgroup.
3. [InnerClass/Count](InnerClass/Count.lean) forces large conjugacy classes **inside** the first normal closure. [ClassWalk/Tests](ClassWalk/Tests.lean) produces a common family of short words testing commutation.
4. [Incidences/Exclude](Incidences/Exclude.lean) counts agreements on a single letter in two ways. This excludes two large commuting families even for a fixed-point threshold above the square root of the degree.
5. [Amplify/Plenty](Amplify/Plenty.lean) turns this exclusion into growth after pinning. [OrbitPins/Contradiction](OrbitPins/Contradiction.lean) runs the commutator argument on the large orbits of the second normal closure. One pin controls an entire orbit.
6. [OrbitPins/Diameter](OrbitPins/Diameter.lean) proves the estimate for large degrees and then absorbs the exceptional degrees into one constant. The graph-to-word conversion is in [Endpoint/WordBound](Endpoint/WordBound.lean).

For an explanation starting from the word bound, see the [proof guide](Guide.md).

## Where the exponent comes from

The displacement exponent is $4.2979$. The passage to words adds $0.5001$. See [Residual/Obstruction](Residual/Obstruction.lean). A short element of order greater than the degree now suffices at displacement $n^{0.100}$. The proof of [retune](FromWord/Reduction.lean) charges any excess in initial radius against log-volume in the same ball. The sharper refinement in [Parameters](Parameters/Complete.lean) and the smaller index in [SeePrime](SeePrime/Reach.lean) allow this threshold. [Auxiliary](Residual/Auxiliary.lean) delays the use of the period bound to the end of the first climb. The counting step requires $2(0.533-0.4645)<0.15$ and the walk fits because $0.312+0.037+4(0.15)<0.96$. The last tree needs $0.312+2(0.533-0.4645)+0.005<0.49$. These inequalities show where the final stage has slack.

The [short-word theorem](FromWord/Combined.lean) first treats a generating set admitting a short word of order greater than the degree. Averaging over the requested images reduces the fourth-moment calculation to one relative permutation. This gives a shorter walk. See [Formation/Relative](Formation/Relative.lean) and [Six.Column.amplify](Formation/Step40.lean). Two auxiliary tuple laws in [Formation/Step41](Formation/Step41.lean) let the main iteration use a smaller coefficient for the cost of raising the tuple level. The tuple argument stops at log-volume $n^{0.0241}$ or at a nonidentity element fixing at least $n^{0.545}$ letters. The final theorem requires no witness, probability distribution or lower bound on the weight of a generator.

## Scope and provenance

The training estimates and the regular representation machinery use Adam Thomas’s [faster diameter branch](https://github.com/seaneberhard/alternating-diameter-lean/tree/68f4ee8c7e0fc3012fe56fd63432316b473a3ac4/diameter). The training files regroup modules and specialize the hypotheses for the new proof. The original module names appear in comments. [Upstream.txt](verification/Upstream.txt) lists the unmodified imports. The companion files Ten, Endpoint, Lifting and Final give the remaining reductions. Larger exponents and other auxiliary theorems can be found among the imports. The theorem specified above is the target of this check.

## Checking the certificate

Lean 4.36.0 and mathlib are pinned. From the directory containing this README, run the following commands with Git, elan, Python 3 and a working network connection to fetch the dependencies. Provision space for the Lean toolchain, mathlib and the full growth project. Limit concurrent Lean workers on a machine with modest memory.

```sh
sha256sum -c SHA256SUMS
lake update
lake exe cache get
LEAN_NUM_THREADS=1 lake build Workshop
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake build PowerGap.UniformAssemble
lake env python3 Setup.py .lake/packages/powergap/powergap/.lake/build/lib/lean Diameter
lake env lean --setup Diameter.setup.json -s 262144 -j1 -DmaxRecDepth=65536 -DmaxHeartbeats=4000000 -DwarningAsError=true Diameter.lean
```

Setup.py retains each PowerGap proof artifact, including private declarations, and omits its optional runtime code from the import table. This accommodates systems with a tight limit on memory mappings. On a host with sufficient mappings, ordinary `lake env lean` with the same flags and no setup argument is another option.

For separate kernel checks, the following files replay declarations with their transitive dependencies from an empty Lean kernel environment.

```sh
for file in Replay.lean ReplayEndpoint.lean ReplayLift.lean ReplayTrain.lean
do
  lake env lean -s 262144 -j1 -DmaxRecDepth=65536 -DmaxHeartbeats=4000000 "$file" || exit 1
done
```

[Build.txt](verification/Build.txt) lists the 307 modules checked from the tuple estimates through the final diameter comparison, with source hashes and the results of [Audit.lean](Audit.lean). [Training.txt](verification/Training.txt) covers the training modules and the full implication from the three growth and series inputs. [Diameter.txt](verification/Diameter.txt) records the direct Lean check of the unconditional theorem with the growth import. The independent training replay stops at the three growth and series inputs. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. Counts include compiler-generated auxiliary declarations. The verification logs come from the checked module builds and replay commands. The packaging step verifies the source manifest and the ZIP contents.

