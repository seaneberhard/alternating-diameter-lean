# Alternating group diameter and word length with exponent 6.22

[**Short conjugates and short powers in alternating groups**](../notes/short-conjugates.pdf) · Theorem 12, pp. 72–77.

For some absolute natural number $C$, every generating set $S$ of $A_n$ satisfies

$$
  \operatorname{diam}(\operatorname{Cay}(A_n,S)) \le C n^{6.22}.
$$

The graph is undirected. The same $C$ works for every $n$ and every $S$. Each element of $A_n$ is a product of at most $C n^{6.22}$ letters from $S \cup S^{-1}$. The proof gives no practical numerical value of $C$.

Import `Six` or `Six.Main`. The three statements in [Main.lean](Main.lean) belong to the namespace `Diameter250.Faster`.

| Theorem | Statement |
| --- | --- |
| `alternating_diameter_622` | Both conclusions with all quantifiers explicit |
| `diameter_622` | The same statement using [RealBound](../Faster/RealBound.lean) at the exact real exponent $622/100$ |
| `words_622` | The word bound alone |

## Build and check

Use the pinned Lean version and dependencies. From the repository's `diameter` directory run

```sh
lake exe cache get
lake build Six
lake env lean -s 65536 -j1 -DmaxRecDepth=32768 CheckSix.lean
lake env lean -s 262144 -j1 -DmaxRecDepth=32768 ReplaySix.lean
```

For just the main theorem and its imports, `lake build +Six.Main:olean` suffices. Build the whole library before running [CheckSix.lean](../CheckSix.lean), which follows every theorem in the library, including auxiliary proofs. It rejects local axioms, unsafe or partial dependencies and any axioms outside `propext`, `Classical.choice` and `Quot.sound`.

[ReplaySix.lean](../ReplaySix.lean) follows the dependencies of the three statements above, checks that they include the finite simple group growth theorem `BGT.Gap.Power.certified_endpoint` and replays the declarations in an empty Lean kernel environment. The replay can take several minutes. Neither check needs any external arithmetic tables or scripts. The default build and `verify.sh` still concern the earlier exponent 18.

## Reading the proof

1. [Endgame](Endgame.lean) reduces the last step to the opening estimates in [NestTailFinish](NestTailFinish.lean) and the diagram count in [LateBranch](LateBranch.lean). [TrainingFactory](TrainingFactory.lean) supplies the training samples for all sufficiently large degrees.
2. [Upstream](Upstream.lean) uses the growth theorem and the opening law from the earlier proof. [OrbitOrdinary](OrbitOrdinary.lean) and [OrbitComplete](OrbitComplete.lean) give a short word of large order. [Obstruction](Obstruction.lean) obtains a single vector against which all the later walks are tested.
3. [TrainingTelescope](TrainingTelescope.lean) bounds the lists. The initial term is $E_m-U$, where $U=E(r)$. Only the shifted terms are differences $E_{m+jd}-E_{jd}$ with $j\ge1$. [PromoFinal](PromoFinal.lean), [MomentForecast](MomentForecast.lean) and [TrainingRows](TrainingRows.lean) prove the improvement of the law. [CostTrain](CostTrain.lean) checks the 409 inequalities in the 34 columns.
4. [BlockStop](BlockStop.lean), [RouteFinish](RouteFinish.lean) and [WalkComplete](WalkComplete.lean) deal with fixed letters and with reading the words. [NestEncoding](NestEncoding.lean) and [NestSaturated](NestSaturated.lean) give the count of diagrams of positive excess $b$ used in [LateBranch](LateBranch.lean). The bound $(8q)^{12b}$ suffices.
5. [CostSchedule](CostSchedule.lean) checks 184 intervals for one start and 120 for the other. [CostRounded](CostRounded.lean) and [CostWalk](CostWalk.lean) handle the integer tuple sizes and the radius bounds. [Assembly](Assembly.lean) applies the estimates to the actual walks. [Reduction](Reduction.lean) rules out both ways of ending the walk and invokes the uniform bound for the remaining degrees.

The section and source line references in comments refer to the 27 December 2026 draft of *Short conjugates and short powers in alternating groups*. The final result is Theorem 12. Some intermediate statements take hypotheses supplied by later modules. [Main.lean](Main.lean) discharges them all.
