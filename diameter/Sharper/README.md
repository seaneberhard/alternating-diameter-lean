# Alternating group diameter with exponent 10.76160

For every degree $n$ and every generating set $S$ of $A_n$, the undirected Cayley graph has diameter at most $C n^{10.76160}$. The same absolute constant $C$ bounds the length of a word for each even permutation, using letters of $S$ and their inverses, by $C n^{10.76160}$.

Import `Sharper`. The two statements in [Sharper.lean](Sharper.lean) are `Diameter250.Faster.diameter_sharper` and `Diameter250.Faster.words_sharper`. The first uses [RealBound](../Faster/RealBound.lean) and includes both conclusions. The second spells out the word bound. The extension builds on [the previous proof of exponent 11.3](../Faster/README.md) and uses [Sean Eberhard’s growth theorem](../Bridge.lean) with exponent $763/263$.

## Where the exponent comes from

Write $B_r$ for the word ball and $E(r)=\log |B_r|$. The proof for sufficiently large $n$ separates finding a single permutation from the distributional estimates. The four terms in the exponent are

$$
 1.76250 + 1.61000 + 0.67200 + 6.71710 = 10.76160 .
$$

1. **Find a word of large order.** Unless the diameter is already at most $n^{8.583}$, [TargetTable.transport](TargetTable.lean) moves any ordered pair of distinct letters to any other in radius $n^{1.61}$. [NextVariable.opening](NextVariable.lean) reaches the opening number of letters, $\lceil(1000\log n)^2\rceil$, at the extra cost of a factor $n^{.15250}$. We can now prescribe enough disjoint cycles to force order greater than $n^3$. See [PairStart.ordinary](PairStart.lean).
2. **Use its powers.** A word of length $R$ supplies the first $\lfloor n^{1.61}\rfloor$ powers at cost $n^{1.61}R$. The proof uses periods to bound the lists of possible images. [EdgeChoice](EdgeChoice.lean) selects a length of observation, [EdgeRead](EdgeRead.lean) decodes the observations, and [EdgeList](EdgeList.lean) bounds the number of lists. [FineForecast](FineForecast.lean) uses two tests to give lists of width at most $n^{.026601}$.
3. **Increase the tuple length.** The original opening law remains available for the tests on shorter tuples. [SoftBase](SoftBase.lean) asks only for relative error $n^{-k}$ at each new level $k$. [SoftBatch](SoftBatch.lean) and [FinePosterior](FinePosterior.lean) control the joint events in the proof. For $q=\lceil .146k\rceil$ and at most $.999k$ further positions the saving is at least $.1895\cdot .146-.026601\cdot .999>.00109$. [FinePromotion](FinePromotion.lean) increases the degree to $\lfloor1.145k\rfloor$ at a radius multiplier of at most $17000$. This fits under $1.1449^{72}$. In [FineAt](FineAt.lean), increases in $E(r)$ or $k$ pay for successive steps through $E(r)^{264}k^{72}$. Both quantities are at most $n^{.002}$ before a further step. This accounts for $.002(264+72)=.672$.
4. **Finish.** Given the opening law, [FastFixed](FastFixed.lean) handles a nonidentity element with at least $n^{.804}$ fixed points at cost $n^{6.354}$ times the current radius. If $E(r)\ge n^{.002}$, [DirectVolume](DirectVolume.lean) gives the larger allowance $n^{6.7171}r$. It uses the uniform law on the ball together with a restriction of the opening law. [LowClimb](LowClimb.lean) compares consecutive powers and [LowEnd](LowEnd.lean) converts the result into a diameter bound.

[FineMain.general](FineMain.lean) assembles these estimates. [FineMain.all_radii](FineMain.lean) also gives a conditional result for sufficiently large $n$. A single word of length at most $R$ and order greater than $n$ implies

$$
 \operatorname{diam}\le n^{8.99910}\max(n^{.24},R).
$$

In particular $R=n$ gives exponent $9.99910$. The existence of such a word at that radius for arbitrary generators is open here.

## Checking the result

Use the pinned Lean version and dependencies. From the `diameter` directory run

```text
lake exe cache get
lake build +Sharper:olean
lake env lean -s 65536 -j1 -DmaxRecDepth=32768 CheckSharper.lean
```

[CheckSharper.lean](../CheckSharper.lean) follows the proof dependencies of both statements. It checks that the growth certificate and key intermediate theorems occur, rejects unsafe and partial declarations and checks the axiom list against `propext`, `Classical.choice` and `Quot.sound`. The library keeps its short module names under this directory. The earlier default target and its audit are unchanged by this extension.
