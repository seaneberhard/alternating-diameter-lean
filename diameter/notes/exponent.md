# Where the exponent comes from

This note is for readers of the [qualitative proof](alternating-diameter.pdf) who want to follow the numerical bound in [Lean](../Improved/Main.lean). Let $L=\log n$, write $B_r$ for the symmetrised ball, and put $E(r)=\log |B_r|$.

## Four contributions

| Stage | Exponent of $n$ | Main declaration |
| --- | ---: | --- |
| Obtain the initial law | 4.22 | [`Later.seed_fast`](../Improved/FromGrowth.lean) |
| Put the required powers in the ball | 3 | [`powers_2`](../Improved/Powers.lean) |
| Raise the volume or the tuple level | 0.9632 + 0.01 | [`after_level`](../Improved/Account.lean) |
| Finish | 14.7 | [`Fast.exits_fast`](../Improved/FastEnd.lean) |

The sum is $22.8932$. An alternative branch at the start costs at most $16+4.22$. Thus [`assemble`](../Improved/Account.lean) permits the integer exponent 23. Both estimates apply for all sufficiently large degrees, uniformly in $S$. [`uniform_bound`](../Improved/Seed.lean) uses the bound $n!$ on the remaining degrees, treating the trivial group separately. This step changes only the absolute prefactor.

## Reaching the initial level

The growth theorem yields $E(n)\ge L^{2.57}$ for sufficiently large $n$ when the diameter exceeds $n$, since $49/19>2.57$. From this point on the proof uses only this lower bound. The formal starting level is $\lceil(1000L)^2\rceil$.

In the main branch three-letter transport is available in $n^3$ steps. At low volume a [local construction](../Improved/Buffered.lean) converts transport to a law cheaply. A new argument below gives four-letter transport at radius $n^{3.02}$. [`start_width`](../Improved/FromGrowth.lean) reaches a block of order $\sqrt L$ by radius $n^{3.05}$. The remaining [blocks](../Improved/Boot.lean) and the [last increase](../Improved/FinalJump.lean) cost a factor $n^{1.17}$. If the ball is already large, one can afford a slower start and use the large-volume exit straight away.

## Three letters suffice for the first step

Here is the extra argument in [the numerical proof of §4](../Improved/FourRadius.lean). The reading copy starts with a law on four letters. The numerical proof starts with three. It uses the fourth letter for the first time in the *conclusion* of the following argument.

Suppose that no short nonidentity element moves at most a quarter of the letters. Short here means length at most $2n$. Let $r=n^{3.01}$. If four-letter transport at radius $n^{3.02}$ fails, the [clipping argument](../Improved/WideSlice.lean) gives nested loopless digraphs $G\subseteq H$ on the letters, a prefix $P$ of size two and a degree bound $1\le d\le 0.51n$. The in- and out-degrees in $H$ are at most $d$, while $|G|\ge (1-2/L^2)nd$. Every word of length at most $3r$ fixing $P$ sends $G$ into $H$. The inverse square logarithm costs a polylogarithmic factor in the word length. The [radius calculation](../Improved/FourRadius.lean) absorbs it.

Pick a vertex $o$ with at least $(1-4/L^2)d$ out-neighbours in $G$. Write $D\subseteq F$ for its two out-neighbourhoods. In a trial draw $\sigma$ from the three-letter law in $B_r$ and pin $\sigma^{-1}(P\cup\{o\})$. Thus any word fixing the pins takes the relabelled $G$ into the relabelled $H$, provided its length is at most $r$. This follows by conjugating by $\sigma$.

### Follow one possible image

Fix distinct $x,y$. We seek to rule out every short $g$ fixing the pins and sending $x$ to $y$. While there is such a word, keep two equal-sized sets $U,V$ such that **every** such word sends $U$ onto $V$. Start with the two singletons. To get the next pair, take a lower set for the update of $U$, then [close it](../Improved/LinkedSets.lean) under all words of length at most $4n$ fixing the pins and $x$. Any two candidate words $g,h$ give the same image of the closure because $h^{-1}g$ is one of those words. Use that image as the next $V$.

Each point added to the closure is obtained by at most $n$ steps, so even after applying $g$ the total length used is at most $4n^2+2n\le r$. This is why the upper set obtained using $H$ bounds the whole update. It is also why we do not pay for earlier relabellings again.

Keep a nominal size $s$ and an error $e$ such that

$$
 (1-e)s\le |U\setminus V|\le |U|=|V|\le(1+e)s.
$$

The [rotation](../Improved/RotationCost.lean) of the reading copy takes $s$ to a useful scale while keeping $e\le1/2$. Write $z=sd/n$.

* When $z$ is small, grow by in-neighbours. The lower set uses $G$, and the upper sets use $H$. To bound the difference from below, [count the neighbours of the union](../Improved/GrowTrial.lean) $U\cup V$ in $G$ and subtract $d|V|$. At a vertex outside the union the chance of a hit is at least the expected number of hits minus the expected number of ordered double hits. This uses at most three letters. With probability at least $1/2$ the update works with $s'=sd$ and an increase of $40/L^2+160z$ in $e$. For small degrees retain the old set too, making $s'=s(d+1)$. The terms $z$ now telescope as $(s'-s)/n$.
* When $z$ is large, [intersect](../Improved/CutTrial.lean) with $\sigma^{-1}D$. The upper estimate uses $\sigma^{-1}F$ on $U$ and the lower estimate uses $\sigma^{-1}D$ on $U\setminus V$. By the second moment, with probability at least $1/2$ the update works with $s'=z$ and an increase of $4/\sqrt z+17/L$ in $e$.

At the final scale $s\le n/40$ and $\exp(-90)\le sd/n\le\exp(90)$. Compare $|U\cap\sigma^{-1}D|$ and $|V\cap\sigma^{-1}D|$. Their difference only sees the disjoint parts, so its second moment is bounded below by a positive constant. The third moments are bounded, since **the row is fixed**. Fixing the row before drawing the permutation saves one query. The [truncation estimate](../Improved/PairedCounts.lean) gives a fixed positive probability that one of the counts exceeds even the other count with $F$ in place of $D$. The possibility $gx=y$ is then excluded, by applying $g$ or $g^{-1}$.

### Share the pins across all pairs

Run the tasks for all distinct $x,y$ using a common sequence of trials. Each pair may skip any trial. Each unfinished task can advance with probability at least an absolute constant $p>0$, whatever stages the others have reached. Give a task with $j$ stages remaining weight $2^j$ and a finished task weight zero. Some trial reduces the sum of weights by a factor at most $1-p/2$. Initially its logarithm is $O(L)$, so [after $O(L)$ trials](../Improved/SharedTrials.lean) all pairs are finished. This uses only $O(L)$ pins. Their images cost $O(L^2)$ in log volume, contradicting $E(n)\ge L^{2.57}$ by the pigeonhole principle.

## Paying for the powers just once

In the notation of Sections 5–7 of the paper, the same $w$ works at all later radii. In Lean the parameter $K=2$ gives a total cost $n^{K+1}$. A preliminary power $b$ removes primes common to almost all periods. Among powers of $w=w_0^b$ of exponent at most $\lfloor n^3/b\rfloor$, let $m$ be the largest number of fixed points. Outside a negligible set every new period is at most $m/b$, and each occurs at most $m$ times. Thus

$$
                         bn\le 2m^2.
$$

This is [`Code.joint`](../Improved/SignalCost.lean). A larger preliminary power entails a larger $m$, so fewer letters are needed in each test. The [two choices of test length](../Improved/Choice.lean) and the [cover of short periods](../Improved/Cover.lean) both fit the same total budget.

The qualitative argument gets equality of short centralisers. The numerical proof allows [several short roots](../Improved/RootCount.lean) with the same power. The logarithm of the multiplicity is $O(L^2)$, small compared with $kL$ from the starting level onwards. [`Prepared.images`](../Improved/PriceLogs.lean) pays for this by using $2\exp(2.01\Delta)$ in the list bound, where $\Delta=E(36r)-E(r)$.

## How the middle steps are charged

The proof stops as soon as $E(r)\ge n^\delta$, with $\delta=8\cdot10^{-7}$, or when a short nonidentity word fixes at least $n^{0.84}$ letters. It also stops if the diameter is already within the final allowance.

In the other cases, a [volume step](../Quantitative/Account.lean) multiplies $E$ by at least $1+1/185000$ for a radius factor of at most 36. Indeed if $E<36000 kL$, the lower bound $\Delta\ge kL/5$ suffices. If $E$ is larger and the volume step fails, [`Split.jump`](../Improved/Promotion.lean) increases $k$ instead. With $\zeta=(140\cdot10^{-6})/4.01$, this gives a factor at least $1+0.99\zeta$ after rounding, at a radius cost at most $10^8$.

Use the potential

$$
                  667000\log E+537000\log k.
$$

On either step the increase covers the logarithm of the radius factor. Before the last step both $E$ and $k$ are below $n^\delta$. The total available potential is therefore at most $(667000+537000)\delta L=0.9632L$. The very last factor is charged separately to $n^{0.01}$. This is the calculation in [`Account.lean`](../Improved/Account.lean).

Two points explain how the estimates permit this choice of $\delta$.

* In the [fixed-point argument](../Quantitative/Broad.lean), four conjugates leave at least $n^{0.355}$ common fixed points and have a large orbit on pairs. One [additional conjugate](../Improved/Branch.lean) joins the pair orbits. This leaves at least $n^{0.194}$ common fixed points, with at least $n^{0.838}$ fixed by the distinguished generator inside the large orbit. The inequality $0.193+0.838>1$ provides room for the final intersection. The proof checks at most 1,250 pairs, choosing the next pair outside the letters already exposed. There are at most 5,000 queries on any branch.
* The sparse part of a suffix can be estimated by revealing the prefix exactly. The bounded part uses a [prediction list](../Quantitative/WideForecast.lean). It suffices that a constant fraction of letters is predictable with constant probability. For the largest single-letter probabilities [a count of agreements](../Improved/AtomCollision.lean) gives a direct second-moment bound. [Successive truncations](../Quantitative/Multiscale.lean) handle the remaining probabilities. The two applications use different thresholds and are combined in [`Bill.lean`](../Improved/Bill.lean).

## The main remaining cost

Unless the small-support or larger-volume argument finishes sooner, transport and a local law take us to at least $n^a$ letters for $a=7999/10^{10}$. The last stage passes to a third of the letters and uses the whole-group theorem. For a positive walk, the comparison of the 255th and 256th powers permits the [number of steps](../Improved/Factor.lean) to be bounded using $2.012\log(1/a)$ in the exponent. [`Fast.end_cost`](../Improved/FastEnd.lean) converts the walk to short words, taking a square root and paying also for the logarithm of the group order. The radius cost here is $n^{14.69}$ after rounding, plus the $n^{0.01}$ factor to reach the law. The fixed-point exit is covered by the same budget.

Each improvement to $\delta$ must be balanced against the cost of reaching that level. With the other estimates unchanged, multiplying $\delta$ by a factor $b$ saves about $\log b$ in the last stage and multiplies the middle cost by $b$. A bound near 2 would require changes to the argument at both ends as well as in the middle.
