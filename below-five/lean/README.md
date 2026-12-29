# Lean companion to Alternating group diameter below five

Version 61 of the Lean companion goes with the [version 60 reading copy](../alternating-diameter.pdf). It covers selected finite proofs used in the paper. It does not contain an end-to-end proof of exponent 4.59. In particular it does not take an unproved diameter estimate as a Lean axiom. The scope and inputs of the principal results are listed below.

The project contains 39 proof modules with 4,593 lines including comments and blank lines. The import file `Ten.lean` and the checker `Replay.lean` are excluded from the line count.

## How to verify the proofs

This project uses Lean 4.36.0 and the pinned mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this folder run

```sh
lake exe cache get
lake build
lake env lean -s 262144 -j1 -DmaxRecDepth=65536 Replay.lean
```

See the [verification log](Verification.txt) for the clean build and replay. The replay checks all theorem declarations from the imported project modules. For this version, the kernel replayed 500 theorem declarations including auxiliaries. The 23,564 declarations in the dependency graph use only `propext`, `Classical.choice` and `Quot.sound`. It follows their dependencies and checks the proof terms again in an empty kernel environment. The checker is based on the approach in [CheckSix](https://github.com/seaneberhard/alternating-diameter-lean/blob/68f4ee8c7e0fc3012fe56fd63432316b473a3ac4/diameter/CheckSix.lean) and [ReplaySix](https://github.com/seaneberhard/alternating-diameter-lean/blob/68f4ee8c7e0fc3012fe56fd63432316b473a3ac4/diameter/ReplaySix.lean).

The [import file](Ten.lean) prints the axiom dependencies of 76 named results. The project needs only mathlib and its usual dependencies. The separate project giving the full exponent [6.22](https://github.com/seaneberhard/alternating-diameter-lean/blob/68f4ee8c7e0fc3012fe56fd63432316b473a3ac4/diameter/Six/Main.lean) is not imported.

## Main addition since version 60

The involution estimate in Lemma 7.4, page 34, has a complete finite proof here, with an improved coefficient. For a law P on a finite permutation group of positive degree n, take u and v independently from P. Let A be any upper bound on the mass of every left coset of every elementary abelian 2-subgroup. Write F for the number of letters fixed by u⁻¹v. Then

    E[(F)ₗ] ≤ 2(n)ₗ A + 4(n²+1) E[(F)ₗ 1{(u⁻¹v)² ≠ 1}].

Here (F)ₗ denotes a falling factorial. The paper uses 100n⁴ in place of 4(n²+1). Both choices give the same asymptotic exponent.

For a fibre of mass m write b for the mass of ordered pairs with nonidentity square in that fibre, using the product weights. Take k with 2ᵏ larger than the group order. If

    m² > 2Am + 4(k+1)b,

put e = m / (2(k+1)). If the surviving mass is at least m/2, removing the current coset leaves at least m/2 − A available. Since b < (m/2 − A)e, that available set contains a point with bad neighbours of mass less than e. Choose a base point in this way and keep its compatible neighbours. At each further choice take a point outside the coset generated so far and keep only its compatible neighbours. The differences from the base point are commuting involutions. The resulting group doubles at every step. Through the base choice and k further choices we lose at most (k+1)e, so all choices are possible. The final group would have order 2ᵏ. Sum the resulting inequality over the fibres and the input tuples.

| File | Result |
| --- | --- |
| [Cube](Ten/Cube.lean) | Pairwise compatibility and the subgroup doubling step |
| [Fibre](Ten/Fibre.lean) | Weighted greedy argument, including zero masses |
| [InvolutionTrace](Ten/InvolutionTrace.lean) | Reindexing the fibre sum and the resulting bound for any finite action |
| [TupleTrace](Ten/TupleTrace.lean) | `Ten.Involution.estimate` for arbitrary permutation subgroups and ordered tuples |
| [Cosets](Ten/Cosets.lean) | Stability of the coset bound under inversion and independent left and right multiplication |
| [TraceGrowth](Ten/TraceGrowth.lean) | `Ten.Involution.extend` in Section 8. With the old moment at most 3 and F ≤ B on supported quotients of nonidentity square, the new moment at t+j is at most 2(n)ₜ₊ⱼ A + 12(n²+1) Bʲ |

## Other additions

* [Escape](Ten/Escape.lean), [SignStates](Ten/SignStates.lean) and [Exposed](Ten/Exposed.lean) prove the sign count of Lemma 5.4. The key statement is `Ten.Escape.exposed`. A core satisfying the degree, marking and incidence assumptions has at most 40J possible states with both signs allowed. At least one string in each block of 40J+1 independent signs must escape. This gives the exponential bound for an orbit larger than 40J. The probabilistic construction and trimming of the exposed graph remain to be formalized.
* [Independent](Ten/Independent.lean) proves the estimate for two independent left routes in equation (15). It uses the child estimates and control of the middle law on the exceptional sets. [Diagonal](Ten/Diagonal.lean) gives the shared case and the reset by three independent copies. The full recursion with all its geometric assumptions remains on paper.

## Earlier modules

* Ten.TraceBlocks gives the finite sum inequality in Lemma 3.2 after the block decompositions are supplied.
* Ten.KernelRoute proves the quotient correction for the small orbits in Section 5.7, starting from the two-tuple routing hypothesis.
* Ten.Diagonal gives the three-copy estimate in Section 5.8 and averaging with a shared conjugator. It assumes the stated cap on the middle law.
* Ten.Epoch gives subadditivity for the quadratic form of the Cayley transform. The individual contractions may fail to commute.
* Ten.RowTransfer proves the signed row estimate, including the reduction from repeated coordinates to distinct labels.
* Ten.RowSmoothing proves the projection, sum of squares and convolution inequalities for a row. The operator norm estimates are hypotheses in the smoothing argument.
* Ten.Reference proves the finite inequality for the reference word using a positive contraction.
* Ten.Multiscale proves the new induction on intermediate heights in Corollary 2.2, conditional on the one-step conversion and monotonicity of the exponents.
* Ten.Volume covers the binary-product count, abelian quotient size bounds and derived series stabilization used in Sections 27–29.
* Ten.TreeWeights covers the tree estimates used in Section 5, including the radius, error and prefix bounds.
* Ten.ListVariance proves the selection and variance inequalities for Section 9 as well as the iteration for the radii.
* Ten.Squares and Ten.Shifts cover the combinatorial argument for finding differences with nonidentity square and estimating the exceptional fibres in Section 23.
* Ten.Routing.iterated proves the conjugation estimate in Section 5.1. The module also contains a variant for longer cycles.
* Ten.Markers.read_product and Ten.Markers.amplify cover the product reading and a version of the resulting growth inequality in Section 7.1.
* Ten.Three.thirty_two and Ten.Three.mark_count cover the small-group and counting steps used in the three-factor argument.
* Ten.Centres contains the quadratic identities and inequalities used in Section 7.5.
* Ten.Selection.shifted is the shifted conditional selection estimate used in the prediction argument.
* Ten.Walk.family and Ten.Walk.packing prove the simultaneous walk and packing statements under the explicit hypotheses of Ten/WalkMain.lean.
* Ten.Cyclic.fixed_count proves the automorphism estimate for cyclic subgroups of a finite group.

The trace comparison, most asymptotic and probability arguments, the group construction and the final passage to diameter are still on paper.

The numerical certification in the paper uses separate Python scripts with integer intervals. The [programs and tables](../paper/) accompany the version 60 reading copy. There is no Lean verification of those scripts.
