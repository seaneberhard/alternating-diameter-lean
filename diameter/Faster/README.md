# Alternating group diameter with exponent 11.95

The entry point is [Main.lean](Main.lean). For every degree $n$, every generating set $S$ of $A_n$ and every $g$ in $A_n$, there is a word for $g$ in $S$ and its inverses of length at most $C n^{11.95}$. One absolute constant $C$ works for all degrees and all generating sets.

* `Diameter250.Faster.diameter_fast` proves [RealBound](RealBound.lean) at the real exponent $1195/100$. It gives both the Cayley graph diameter and the word bound.
* `Diameter250.Faster.words_fast` spells out the word bound without intermediate definitions.
* [Account.lean](Account.lean) proves `from_growth_fast` with an explicit growth input. [Main.lean](Main.lean) supplies Sean Eberhard’s `Later.rich_eventually`.

## Why the exponent goes down

At radius $r$ keep track of $E$, the logarithm of the number of elements in the ball, and $k$, the length of the ordered tuples on which we have an approximately uniform law. When the ball grows quickly, the increase in $E$ pays for a longer word. When it grows slowly, we use the same words to control longer tuples. Two changes make this second option cheaper.

### Count the same list at many radii

Fix a list of points and count its possible images under words of length at most $r$ that put every entry in a chosen period class. Write $D$ for the logarithm of this count when the set is nonempty. The problem is that several words give the same list. The differences between such words belong to a stabilizer.

Use radii $R_i=2.078^i r$, writing $E_i$ for the logarithm of the ball size. If $E_i>1.00229^i E$ for any $2\le i\le176$, we move to that radius. Otherwise we can afford to compare the same count across all these balls.

Let $H_i$ be the log size of the list stabilizer inside the ball of radius $R_i$. Let $C_i$ be the log size of the centralizer of the chosen power inside the ball of radius $6 R_i$. The two estimates from [IterList](IterList.lean) and [Commute](Commute.lean) are

$$
D\le H_{i+1}-H_i+C_i+A,\qquad
2C_i\le C_{i+7}+E_{i+8}-E_{i+7}+B.
$$

Here $A$ bounds the cost of taking roots and $B=A+2\log n$. Sum the first inequality for $5\le i\le116$. All the intermediate stabilizer counts cancel. Apply the second inequality eight times to the resulting centralizer sum. Each application halves the contribution still to be estimated, and the differences of the $E_i$ cancel inside each interval. [Telescope](Telescope.lean) and [LongList](LongList.lean) give $D\le0.00598E$, uniformly in the list length.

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

[Opening](Opening.lean) either finishes early or produces the initial law at radius $n^{2.31}$. Preparing powers multiplies this by $n^{2.001}$. In the iteration the quantity

$$
320\log E+93\log k
$$

increases by at least the logarithm of each radius multiplier. Indeed $1.00229^{320}\ge2.078$, and after rounding the level gain is at least $1.1449$, with $1.1449^{93}\ge290000$. Before the last step, both $k$ and $E$ are bounded by $n^{0.00199}$. The iteration therefore costs at most $(320+93)\times0.00199=0.82187$ in the exponent, apart from a constant for the last step.

[Mid](Mid.lean) handles large balls. [Fixed](Fixed.lean), [Reserve](Reserve.lean) and [Routes](Routes.lean) handle the appearance of a nonidentity word with many fixed points. The larger of the two exit costs is $6.816$. Thus

$$
2.31+2.001+0.82187+6.816=11.94887<11.95.
$$

The slack absorbs the fixed constants. [RealBound](RealBound.lean) handles the remaining small degrees.

## Reproduction

Base revision of [Sean Eberhard’s repository](https://github.com/seaneberhard/alternating-diameter-lean/tree/cbf53a612b7e1b69a4e7524b0772108b6903a3a3) is `cbf53a612b7e1b69a4e7524b0772108b6903a3a3`. Use the pinned Lean 4.36.0 toolchain and dependencies. The extension adds the Thirteen and Faster libraries to the lakefile. Reduction contains the required parts of the earlier short-words development. The manifest stays unchanged.

From the `diameter` subproject run

```text
lake exe cache get
lake build +Faster.Main:olean
lake env lean -s 65536 -j2 -DmaxRecDepth=32768 CheckFast.lean
lake env leanchecker --fresh -v Faster.Main
```

[CheckFast](../CheckFast.lean) adapts Sean’s `audit/Inspect.lean`. It traverses the proof dependencies, checks that the two new estimates occur in the proof and rejects unsafe or partial declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The growth certificate `BGT.Gap.Power.certified_endpoint` must occur in the two unconditional proofs and be absent from the conditional proof. The last command replays the imported declarations with Lean’s own kernel.
