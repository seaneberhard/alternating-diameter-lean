# Alternating group diameter with exponent 11.3

The entry point is [Main.lean](Main.lean). For every degree $n$, every generating set $S$ of $A_n$ and every $g$ in $A_n$, there is a word for $g$ in $S$ and its inverses of length at most $C n^{11.3}$. One absolute constant $C$ works for all degrees and all generating sets.

* `Diameter250.Faster.diameter_fast` proves [RealBound](RealBound.lean) at the real exponent $113/10$. It gives both the Cayley graph diameter and the word bound.
* `Diameter250.Faster.words_fast` spells out the word bound without intermediate definitions.
* [Account.lean](Account.lean) proves `from_growth_fast` with an explicit growth input. [Main.lean](Main.lean) uses [Tiny](Tiny.lean) to apply Sean Eberhard’s growth theorem at the smaller radius.

## Why the exponent goes down

At radius $r$ keep track of $E$, the logarithm of the number of elements in the ball, and $k$, the length of the ordered tuples on which we have an approximately uniform law. When the ball grows quickly, the increase in $E$ pays for a longer word. When it grows slowly, we use the same words to control longer tuples. We save on the initial law, on counting possible images of a list, and on the number of coordinates needed in the fourth moment.

### Get to ordered pairs sooner

Unless an earlier case already proves the diameter bound, we first obtain the ordinary opening law at radius $n^{2.31}$. A ball that already has enough elements, or a nonidentity word with many fixed points, now gives an early exit. In the other case we can revisit the opening at a smaller radius. The two constructions use the same generators, so we pay for whichever one we use to build the subsequent words.

Write $B$ for the ball of radius $s=n^{0.001}$. The growth theorem at this smaller radius gives $|B|\ge n^3$. For each ordered pair $x$ of distinct letters put

$$
 w(x)=\Pr_{g,h\in B}[gx=hx]
$$

with independent uniform choices. By Cauchy–Schwarz, $w(x)\ge 1/|Bx|$. If $g\ne h$, the word $h^{-1}g$ fixes fewer than $n^{0.804}$ letters. Hence

$$
 \sum_x w(x)\le n^{1.608}+n^2/|B|\le 2 n^{1.608}.
$$

Every pair has a neighbourhood of weight at least half within $O(\log n)$ steps in $B$. Indeed the successive neighbourhoods have size at most $n^2$, so one of these enlargements at most doubles the size. Each point of the smaller neighbourhood has all its $B$-images in the larger one. Summing the reciprocal sizes proves the claim. As long as a target is missing we can add a disjoint neighbourhood by going out another $O(\log n)$ steps. The total weight bounds the number of these additions. This gives pair transport at radius $O(s n^{1.608}\log n)\le n^{1.61}$ for large $n$.

See [CollisionMass](CollisionMass.lean), [FixPairs](FixPairs.lean), [PairWeight](PairWeight.lean), [LocalMass](LocalMass.lean), [Packing](Packing.lean) and [PairReach](PairReach.lean). The same small ball supplies words fixing prescribed letters in [Improved/Impossible](../Improved/Impossible.lean) and [Improved/Lift](../Improved/Lift.lean). This matters because up to $n$ of these words may be used consecutively in the next steps.

### Count the same list at many radii

Fix a list of points. Write $D$ for the logarithm of the number of its possible images in a chosen period class under words of length at most $r$, assuming at least one such image exists. Put $R_i=(5\cdot 2.003^i-2)r$, and let $E_i$ denote log volume at $R_i$. If a radius multiplier $x$ between $3$ and $10^{120}$ gives log volume above $x^{1/264}E$, take that step. Otherwise we can bound each $E_i$ needed below.

Write $H_i$ for log size of the list stabiliser at radius $R_i-r$ and $C_i$ for log size of the centraliser of the chosen permutation at radius $6R_i$. [IterList](IterList.lean) and [Commute](Commute.lean) give

$$
D\le H_{i+1}-H_i+C_i+A,\qquad
2C_i\le C_{i+12}+E_{i+13}-E_{i+12}+B.
$$

Here $A$ pays for taking roots and $B=A+2\log n$. Sum the first inequality over the first 36 indices, counting the first 12 a second time. The stabiliser terms cancel except at the endpoints. The extra weight on the first block makes the differences in the second inequality cancel two more volume terms. Each subsequent block contributes only half as much as the preceding one. [Telescope](Telescope.lean) and [LongList](LongList.lean) give $D\le0.00598E$, independently of the list length.

### Count only as many coordinates as the law controls

A term in the fourth moment specifies $s$ matches and tests a suffix of length $q$. The full comparison needs $s+4q$ coordinates. There is a useful intermediate range.

| Coordinates available | Estimate |
| --- | --- |
| $s+4q\le k$ | Compare the full fourth moment. |
| $s+2q\le k<s+4q$ | Bound the fourth power of a correlation of vectors of norm at most one by its square. Estimate that square with the matches still prescribed. |
| $k<s+2q$ | Count the matches alone. |

[PairSaving](PairSaving.lean) and [TailSaving](TailSaving.lean) give the middle estimate. [Compare](Compare.lean) and [Difference](Difference.lean) combine the three ranges before conditioning on success. The squared prefix density stays in the bound, multiplied by $n^{-0.349 k}$. This permits $q=\lceil0.146 k\rceil$.

[Train](Train.lean), [Trace](Trace.lean), [Upgrade](Upgrade.lean) and [Promotion](Promotion.lean) turn these two savings into a law at level $\lfloor1.145 k\rfloor$ and radius $290000r$ in the branch where all relevant nonidentity words have few fixed points.

### Pay for all radii together

[Opening](Opening.lean) either finishes early or produces the initial law at radius $n^{1.8147}$. Preparing powers multiplies this by $n^{2.001}$. In the iteration the quantity

$$
264\log E+93\log k
$$

increases by at least the logarithm of each radius multiplier. For a volume step this follows from the test above. For a tuple step, after rounding the level gain is at least $1.1449$, with $1.1449^{93}\ge290000$. Before the last step, both $k$ and $E$ are bounded by $n^{0.00199}$. The iteration therefore costs at most $(264+93)\times0.00199=0.71043$ in the exponent, apart from a constant for the last step.

[Mid](Mid.lean) handles large balls. [Fixed](Fixed.lean), [Reserve](Reserve.lean) and [Routes](Routes.lean) handle the appearance of a nonidentity word with many fixed points. The volume exit costs $6.755$. The fixed-point argument adds $0.013$ by using a fifth power in the routing bound. The larger cost is therefore $6.768$. Thus

$$
1.8147+2.001+0.71043+6.768=11.29413<11.3.
$$

The slack absorbs the fixed constants. [RealBound](RealBound.lean) handles the remaining small degrees.

## Reproduction

Base revision of [Sean Eberhard’s repository](https://github.com/seaneberhard/alternating-diameter-lean/tree/cbf53a612b7e1b69a4e7524b0772108b6903a3a3) is `cbf53a612b7e1b69a4e7524b0772108b6903a3a3`. Use the pinned Lean 4.36.0 toolchain and dependencies. The extension adds the Thirteen and Faster libraries to the lakefile. The changes under Improved adjust the radius of the words used in the opening, the price of renewing the law and the final walk. Reduction contains the required parts of the earlier short-words development. The manifest stays unchanged.

From the `diameter` subproject run

```text
lake exe cache get
lake build +Faster.Main:olean
lake env lean -s 65536 -j2 -DmaxRecDepth=32768 CheckFast.lean
lake env leanchecker --fresh -v Faster.Main
```

[CheckFast](../CheckFast.lean) adapts Sean’s `audit/Inspect.lean`. It traverses the proof dependencies, checks that the named intermediate estimates occur in the proof and rejects unsafe or partial declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The growth certificate `BGT.Gap.Power.certified_endpoint` must occur in the two unconditional proofs and be absent from the conditional proof. The last command replays the imported declarations with Lean’s own kernel.
