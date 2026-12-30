# Lean companion to Alternating group diameter below five

Version 86 of the Lean companion goes with the **version 60 reading copy**. It covers selected proofs used in the paper. The end-to-end proofs of 4.59 and the proposed refinements to 4.585 and 4.582 remain to be formalized. No diameter estimate is assumed as a Lean axiom. The scope and inputs of the principal results are listed below.

The project contains 140 proof modules with 17,251 lines including comments and blank lines. The import file `Ten.lean` and the checker `Replay.lean` are excluded from the line count.

## How to verify the proofs

This project uses Lean 4.36.0 and the pinned mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this folder run

```sh
lake update
lake exe cache get
lake build
lake env lean -s 262144 -j1 -DmaxRecDepth=65536 Replay.lean
```

The [verification log](Verification.txt) records the build and replay. Starting from the 119 modules of version 80, three successive builds each added seven modules. Each build compared the reused sources byte for byte, compiled the new modules with warnings treated as errors, and replayed the whole project. The log records the last of these builds. The replay checks all theorem declarations from the imported project modules. It follows their dependencies and checks the proof terms again in an empty kernel environment. The checker is based on the approach in [CheckSix](https://github.com/seaneberhard/alternating-diameter-lean/blob/68f4ee8c7e0fc3012fe56fd63432316b473a3ac4/diameter/CheckSix.lean) and [ReplaySix](https://github.com/seaneberhard/alternating-diameter-lean/blob/68f4ee8c7e0fc3012fe56fd63432316b473a3ac4/diameter/ReplaySix.lean).

The project needs only mathlib and its usual dependencies. The separate project giving the full exponent [6.22](https://github.com/seaneberhard/alternating-diameter-lean/blob/68f4ee8c7e0fc3012fe56fd63432316b473a3ac4/diameter/Six/Main.lean) is not imported.

## An interval of accelerated steps

[Ten.Interval.Row.run](Ten/IntervalExits.lean) starts from a law of the form $P^*P$ whose tuple trace is at most two at some length at least $n^x$, with mean squared displacement at most $w$. Fix a plan and row satisfying the inequalities in [IntervalStart](Ten/IntervalStart.lean), [IntervalPrice](Ten/IntervalPrice.lean) and [UniformSupply](Ten/UniformSupply.lean). The input includes a permutation $g$ with at most $U$ letters of each given period, and a bound $2JU d(g)\le \delta\sqrt w$. For $x\le y\le Y$, arbitrarily small fixed $\varepsilon>0$ and sufficiently large $n$, the conclusion is one of the following.

* The trace estimate holds at a length at least $n^y$ with mean squared displacement at most $w n^{c(y)+\varepsilon}$, where $c(v)=(\log F/C)\log(v/x)$.
* The iteration stops at a length $n^v$ with $x\le v<y$. The cost at this point is at most $w n^{c(v)+\varepsilon}$. The proof supplies a fixed-letter witness, a large coset of a centralizer of a power of $g$, or a large elementary abelian coset for which a specified auxiliary law is unavailable.

[PeriodClasses](Ten/PeriodClasses.lean) chooses the power of $g$ using a largest class of letters with the same period. [MovingBalls](Ten/MovingBalls.lean) and [SavedVolume](Ten/SavedVolume.lean) track the volume when the centres vary. The interval theorem leaves the choice of parameters and the treatment of the exits to separate arguments.

## Three factors from a coset

[Ten.Three.threeFactors](Ten/RelabelTests.lean) uses $m$ distinct labels from an elementary abelian two-group, translated into a ball of radius $H$. The pairwise quotients must satisfy the prescribed conjugation-invariant test. Assume there is a symmetric law supported at radius $0.00005H$ for which the [square and long-line tests](Ten/LabelRatios.lean) succeed together with probability at least $0.9999$ in each of the two-mask experiments specified by `ClearChance`. Then a law exists with all three bounds

* support radius at most $3.01H$,
* root mean squared displacement at most $1.733H$,
* mass at most $10^7/m^2$ on every coset of every elementary abelian two-group.

[Ten.Interval.Row.cubeExit](Ten/RelabelTests.lean) applies this to the last exit above. Given the small symmetric law, one obtains a nonidentity element fixing at least $n^{0.85}$ letters or an explicit failure of `ClearChance` on a large coset, unless one of the first two exits already holds. The probability estimate itself remains a hypothesis here.

## Uniform growth of tuple length

[Ten.Rise.varyingHeight](Ten/OrdinaryHeight.lean) proves the tuple estimate in the ordinary climb of §4. Fix a compact interval $[a,b]$ of positive exponents and $\varepsilon>0$. For all sufficiently large $n$, take any $a\le x\le u\le b$ and any two tuple lengths $t,s$ satisfying

$$
n^x\le t\le n,\qquad s\le n^u,\qquad 3s\le n.
$$

Let $P_r$ be the transition matrix on ordered tuples of $r$ distinct letters for an arbitrary probability law on permutations of $n$ letters. Assume the $P_r$ are positive semidefinite and $\mathrm{tr}(P_t)\le 2$. There is a single positive integer $q$ such that

$$
q\le n^{2\log(u/x)+\varepsilon},\qquad
\mathrm{tr}(P_r^q)\le 2\quad (0\le r\le s).
$$

The cutoff in $n$ depends only on $a,b,\varepsilon$. The law, heights and lengths may vary with $n$. Taking $u=1$ gives [Ten.Rise.varyingThird](Ten/OrdinaryHeight.lean), the bound at $\lfloor n/3\rfloor$.

The proof constructs the auxiliary parameters and verifies their costs in [WindowBounds](Ten/WindowBounds.lean). [OrdinaryChoices](Ten/OrdinaryChoices.lean) proves a uniform lower bound on the increase of $\log\log t$ in a step. [OrdinaryHeight](Ten/OrdinaryHeight.lean) accounts for the rounded powers and stops at the target length. No schedule of scalar inequalities is needed from the caller.

## One accelerated block

[Ten.Burst.blockPrice](Ten/BurstBlock.lean) verifies the length gain and the trace estimate for a block, including all intermediate integer choices. It starts with an arbitrary probability law $p$ on a permutation subgroup. Write $\mu$ for the law of $g^{-1}h$ for independent samples $g,h$ from $p$.

Fix $0<x\le Y\le 1/4$, $1/2\le\beta\le 1-0.00003$, $m>0$ and $k\ge 3m$. Write $\theta=\beta+0.00003$ and set

$$
A(c,y)=-\sum_{i=m+1}^{m+k}\log\left(1-\frac{cy}{2\theta i}\right),
\qquad C=\frac{A(0.99997,x)}{x},\qquad K=\exp A(0.99999,Y).
$$

Assume $n^x\le s\le n^Y$, the trace on $s$ letters at time $m$ for $\mu$ is at most three, and $p$ is supported at radius $R$. Assume also that each coset of an elementary abelian 2-subgroup has $p$-mass at most $n^{-Gs}$ for some fixed $G\ge K$, and every $g$ of radius at most $2(m+k)R$ with $g^2\ne1$ fixes at most $n^\beta$ letters. Then for all sufficiently large $n$ the trace at time $m+k$ is at most two on some $v$ letters, where

$$
s<v\le Ks,\qquad
(\log n+C)(\log\log v-\log\log s)\ge C.
$$

[The parameter bounds](Ten/BurstParameters.lean) and [the schedule](Ten/BurstSchedule.lean) supply the inequalities for each step. The implementation uses the height at the start of the block throughout, with a rounding margin between the constants 0.99997 and 0.99999.

[Ten.Burst.insertBlock](Ten/TruncatedBlock.lean) allows the law to change. For $m\le 20000$ and $rm=m+k$, it takes a trace bound of two at time $rm$ for the old walk. It assumes the specified half of the $r$-step walk has mean squared displacement at most $W^2$. It restricts that law to radius $10^5 W$, renormalizes, and multiplies on the left by an independent auxiliary law $B$. The coset bound is needed only for $B$. The fixed-letter test uses radius $2(m+k)(R+10^5 W)$ when $B$ is supported at radius $R$. The new independent quotient attains the bounds above at the original time $rm$. The proof uses [monotonicity under insertion](Ten/TraceComparison.lean) and bounds the mass lost by restriction.

## Displacement estimates

[Ten.Charge.Cost](Ten/DisplacementCharge.lean) records a quadratic inequality on a vector in a real inner product space. Two equivalent forms allow one to handle products and restriction to a ball. [Ten.Charge.Sym.symmetricPrice](Ten/SymmetricCost.lean) proves the estimate for the square of a symmetric contraction for every positive $\alpha$ satisfying $\alpha^2\ge 2\alpha+1$. [Ten.Charge.Cost.update and Ten.Charge.priceStep](Ten/SymmetricCost.lean) use $\alpha=2.415$ and give the scalar update for the squared budget.

## What the iteration proves

The 14 modules added in version 70 give two finite iterations of the [one-step proof](One-trace-step-v64.pdf). The law on permutations can be nonuniform, and its weights can vary inside a conjugacy class. The same law is used throughout each iteration. A [window](Ten/TraceWindow.lean) records inequalities between numbers only. The bounds are fields of the Lean structure.

* [Ten.Climb.ordinary_climb](Ten/OrdinaryChain.lean) starts with the trace at most two at one tuple length and power $k$. Take $d$ windows with a positive integer parameter $m$, a final length at most $n$ and positive semidefinite tuple matrices at all lengths. The theorem gives a single positive power $q$ with trace at most two at every length up to the last one, with $m^d q \le (m+1)^d(k+m(m+1))$. This includes the rounding of the powers.
* [Ten.Climb.fast_climb](Ten/FastChain.lean) starts with a trace at most three at time $m$. With positive semidefinite tuple matrices, $m>0$, $k \ge 3m$ windows and bounds on the longer tuples in each step, the trace at the last length at time $m+k$ is at most two. The proof tracks the product of the current time and the square of the excess above one.
* [Ten.Law.tested_climb](Ten/TestedChain.lean) supplies the longer-tuple bounds for a walk with law $p^*p$. It uses the initial trace, a support bound on $p$, a mass bound on cosets of elementary abelian 2-subgroups, a fixed-letter test for elements with nonidentity square, and the scalar inequalities. No intermediate trace estimate is assumed. [Two independent halves](Ten/HalfLaw.lean) of the walk handle odd and even powers.

[Ten.Reference.reference_word](Ten/MaskLaw.lean) gives a separate displacement estimate in a finite-dimensional real inner product space. For a positive self-adjoint contraction $P$ and $k\ge 2$, it controls the quadratic expression for $P^k$ with deterministic endpoint increments. The estimates conditioned on successful predictions remain to be formalized.

## Shortening the tuples

The 20 modules added in version 64 finish the finite trace comparison of Lemma 3.2. They use the same original list of permutations of the letters with nonnegative weights summing to one. The law need not be constant on conjugacy classes. The proof applies to every number of letters with enough room for two disjoint tuples of the longer length.

[Ten.Harmonic.advance](Ten/Advance.lean) takes trace bounds at two lengths t and t+j and the same power m, with positive semidefinite matrices at those lengths. Its scalar hypotheses are specified on pages 3, 5 and 7 of the [supplement](One-trace-step-v64.pdf). It proves that the excess above one of the trace at length v and power m+1 is bounded by the larger of one and the old excess times 1−1/(2m). [Ten.Harmonic.ordinary](Ten/Ordinary.lean) proves the ordinary step starting with just the bound two at length t and power m.

We give the decomposition of tuple functions directly. A harmonic function is orthogonal to every function ignoring one slot. On any subset of the slots take the space of harmonic functions there and pull it back to the full tuple. These spaces span by duality. To prove independence take the alternating sum over a cube on one of the largest summands. Every other summand cancels. A harmonic function whose every such alternating sum vanishes is zero. Thus each degree occurs once per subset of the corresponding size, by an argument independent of any branching rule.

| Modules | Result |
| --- | --- |
| [CubeRows](Ten/CubeRows.lean), [PatternRows](Ten/PatternRows.lean), [MaskedRows](Ten/MaskedRows.lean) | The vanishing criterion by averaging over permutations fixing one tuple, then erasing coincidences |
| [CubeFill](Ten/CubeFill.lean), [IndependentRows](Ten/IndependentRows.lean) | Completion of the cube on the remaining slots and independence of the summands |
| [RowDual](Ten/RowDual.lean), [PullRows](Ten/PullRows.lean), [HarmonicSum](Ten/HarmonicSum.lean) | Spanning and the linear equivalence of equation (8) |
| [SumTrace](Ten/SumTrace.lean), [RowMoves](Ten/RowMoves.lean), [ChangeSlots](Ten/ChangeSlots.lean), [HarmonicTrace](Ten/HarmonicTrace.lean) | Intertwining and trace with binomial multiplicities |
| [RowSpectrum](Ten/RowSpectrum.lean), [HarmonicPower](Ten/HarmonicPower.lean), [TraceWeights](Ten/TraceWeights.lean) | Nonnegative eigenvalue lists at every degree, removal of the degree-zero contribution |
| [ChooseRatios](Ten/ChooseRatios.lean), [LowDegrees](Ten/LowDegrees.lean), [Shortening](Ten/Shortening.lean) | Binomial estimates and the two ranges in equation (10) |
| [Advance](Ten/Advance.lean), [Ordinary](Ten/Ordinary.lean) | Combination with the power step and the case of a single initial trace bound |

## Increasing the convolution power

The 13 modules added in version 63 prove the first part of Lemma 3.2 on page 9 of [the reading copy](https://github.com/seaneberhard/alternating-diameter-lean/blob/91a2e5c56263928a711e30358dfead01867fefa7/below-five/alternating-diameter.pdf). The main statement is [Ten.Twist.power_step](Ten/PowerStep.lean). The proof takes a finite weighted list of permutations and two trace bounds at power m, on t and t+j slots. It gives an upper bound at power m+1 on t+j slots. The matrices on both sets of slots must be positive semidefinite. No decomposition or multiplicity information is supplied by the caller.

The proof uses commuting conjugacy averages on a product of symmetric groups acting on disjoint sets of slots. On each joint eigenspace a normalized character determines a number for each factor, the reciprocal of its mean square norm. Their product is at most the dimension of the eigenspace. Charging the space to the factor with the smallest number gives the power increase by orthogonality. Page 5 of [the supplement](One-trace-step-v64.pdf) details the proof over the real numbers and a shorter proof over the complex numbers.

| Modules | Result |
| --- | --- |
| [TypeFactors](Ten/TypeFactors.lean), [TypeLowest](Ten/TypeLowest.lean), [CharacterDegree](Ten/CharacterDegree.lean) | Normalized character on the product, choice of a factor and dimension bound |
| [TypeCollect](Ten/TypeCollect.lean), [PowerCost](Ten/PowerCost.lean) | Sum the contributions on each factor by orthogonality |
| [DiagonalTrace](Ten/DiagonalTrace.lean), [ActionSpectra](Ten/ActionSpectra.lean), [ActionPower](Ten/ActionPower.lean) | Trace decomposition and the increase in power for commuting actions |
| [MatrixPower](Ten/MatrixPower.lean), [SlotBlocks](Ten/SlotBlocks.lean), [TraceStep](Ten/TraceStep.lean) | Matrix formulation, disjoint sets of slots and insertion of the finite twisted trace estimate |
| [TuplePowers](Ten/TuplePowers.lean), [PowerStep](Ten/PowerStep.lean) | Matrix powers as word laws and the result for the original distribution |

## The twisted trace estimate

The 23 modules added in version 62 give a new finite proof of Lemma 3.1, pp. 7–8 of [the reading copy](https://github.com/seaneberhard/alternating-diameter-lean/blob/91a2e5c56263928a711e30358dfead01867fefa7/below-five/alternating-diameter.pdf). The eight-page [mathematical note](One-trace-step-v64.pdf) gives the precise statement on page 3 and deduces the asymptotic estimate on page 4. The new argument does not require a character ratio bound for permutations with cycles of equal length.

[Ten.Twist.tuples](Ten/TupleTwist.lean) is the main theorem. The law can be any finite weighted list of permutations of the letters, with repetitions, nonnegative weights and the two required positive semidefinite matrices. The scalar hypotheses are explicit. The conclusion bounds the sum of squared twisted traces over permutations of any chosen h positions. Multiplying by h! clears the averaging denominator.

The point of cutting into rows is that a permutation chosen independently on each active row can be corrected on the final rows to recover the original conjugacy class. This lets us bound the trace by an average over a product of symmetric groups on strictly fewer slots. Induction now works with no character estimate at the original cycle type.

| Modules | Result |
| --- | --- |
| [ClassKernel](Ten/ClassKernel.lean), [ClassCollect](Ten/ClassCollect.lean), [ClassAction](Ten/ClassAction.lean), [ClassVector](Ten/ClassVector.lean) | Real joint eigenspaces for conjugacy averages, orthogonality and counting the types |
| [ClassEnergy](Ten/ClassEnergy.lean), [Compression](Ten/Compression.lean), [ShiftAverage](Ten/ShiftAverage.lean) | Averaging inequality with commuting corrections. This proves the instance of equation (1) used in the note |
| [Chains](Ten/Chains.lean), [PermTrace](Ten/PermTrace.lean), [RowTwist](Ten/RowTwist.lean), [RowGroup](Ten/RowGroup.lean) | Construction of the correcting permutation and the trace inequality for positive semidefinite matrices commuting with the slot action |
| [CycleMean](Ten/CycleMean.lean), [CycleTypes](Ten/CycleTypes.lean) | Cycle moments by Burnside’s lemma on colourings, explicit bound on the number of conjugacy classes |
| [LiveCycles](Ten/LiveCycles.lean), [CutPaths](Ten/CutPaths.lean), [CutCount](Ten/CutCount.lean) | Cutting arbitrary cycles into paths, assigning rows and bounding the number of ends |
| [RowMean](Ten/RowMean.lean), [TwistBound](Ten/TwistBound.lean) | Independent row estimates and induction on the number of slots |
| [TupleDelete](Ten/TupleDelete.lean), [Cutoff](Ten/Cutoff.lean), [TupleKernel](Ten/TupleKernel.lean), [TupleDiagonal](Ten/TupleDiagonal.lean), [TupleTwist](Ten/TupleTwist.lean) | Counting equivariant injections, interpolation of falling factorial moments, trace monotonicity on fibres and the full finite theorem |

The proof of equation (1) on page 1 of the note uses complex irreducible representations. The Lean proof uses real inner product spaces and the fact that each element of the row group is conjugate to its inverse.

## The involution estimate added in version 61

The involution estimate in Lemma 7.4, page 34, has a complete finite proof here, with an improved coefficient. For a law P on a finite permutation group of degree n, take u and v independently from P. Let A be any upper bound on the mass of every left coset of every elementary abelian 2-subgroup. Write F for the number of letters fixed by the quotient of v by u, in the order u⁻¹v. Then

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

## Other additions in version 61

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

The construction of the auxiliary laws, most of the probability estimates, the use of these blocks throughout the paper and the passage to diameter still require proof in Lean.

The numerical certification in the paper uses separate Python scripts with integer intervals. The scripts and the reading copy are part of the version 60 source package. There is no Lean verification of those scripts.

