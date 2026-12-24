# Where the exponent comes from

This note is for readers of the [qualitative proof](alternating-diameter.pdf) who want to follow the numerical bound in [Lean](../Improved/Main.lean). Let $L=\log n$, write $B_r$ for the symmetrised ball, and put $E(r)=\log |B_r|$.

## Four contributions

| Stage | Exponent of $n$ | Main declaration |
| --- | ---: | --- |
| Obtain the initial law | 2.33 | [`Later.seed_fast`](../Improved/FromGrowth.lean) |
| Put the required powers in the ball | 2.001 | [`powers_2`](../Improved/Powers.lean) |
| Raise the volume or the tuple level | 1.002 + 0.001 | [`after_level`](../Improved/Account.lean) |
| Finish | 12.663 | [`Fast.exits_fast`](../Improved/FastEnd.lean) |

The sum is $17.997$. An alternative branch at the start costs at most $11+6.29$. Thus [`assemble`](../Improved/Account.lean) permits the integer exponent 18. Both estimates apply for all sufficiently large degrees, uniformly in $S$. [`uniform_bound`](../Improved/Seed.lean) uses the bound $n!$ on the remaining degrees, treating the trivial group separately. This step changes only the absolute prefactor.

## Reaching the initial level

The growth theorem yields $E(n)\ge L^{2.9}$ for sufficiently large $n$ when the diameter exceeds $n$, since $763/263>2.9$. From this point on the proof uses only this lower bound. The formal starting level is $\lceil(1000L)^2\rceil$.

Transport of ordered pairs is available in $n^2$ steps. Suppose first $E(n^{6.29})<n^{.001}$ and every nonidentity element of $B_{2n}$ moves more than $n/4$ letters. When volume is this small, [local mixing](../Improved/Buffered.lean) converts transport into a law at a cost of $n^{.01}$ each time. Here are the radii in [the construction of the first block](../Improved/FromGrowth.lean).

| Number of letters | Transport | Law |
| --- | ---: | ---: |
| $2$ | $n^2$ | $n^{2.01}$ |
| $3$ | $n^{2.02}$ | $n^{2.03}$ |
| $4$ | $n^{2.04}$ | $n^{2.05}$ |
| A block of order $\sqrt L$ | $\le n^{2.06}$ | $n^{2.07}$ |

The remaining [blocks](../Improved/Boot.lean) and the [last increase](../Improved/FinalJump.lean) cost $n^{.26}$ in total. The other branches allow the slower start on four letters. The volume or small-support argument then finishes the proof within the separate budget above.

### A shorter interval for the trace argument

The stronger growth input is used in [the last volume step](../Improved/FinalJump.lean). Once the block argument has given a law on

$$
                   1+\lceil 10000L/\log L\rceil
$$

letters, apply the volume lemma with $u=\lceil L^{1.893}\rceil$ available pins and target $t=\lceil L^{1.886}\rceil$. Indeed $uL<L^{2.9}$, and raising $t/u$ to the power $\lceil 10000L/\log L\rceil$ gives at most $n^{-50}$. If the diameter is still large this gives transport on $t$ letters.

The quantity tracked by the [shuffle argument](../Improved/BridgeBand.lean) is $\log\log(t/L)$. The distance to the target $\lceil (1000L)^2\rceil$ in this variable is at most $0.13$, since its limit is $\log(1/0.886)$. Each doubling gains at least $1/(4.21L)$, so $\lceil 0.548 L\rceil$ doublings suffice. The comparison of a positive walk with short words then costs at most $n^{0.21}$ in radius.

There is one more point about this accounting. A volume step that reaches the final target early gives transport there. The [conversion to a law](../Improved/Renew.lean) must also be cheap. Use the local construction first. If that fails, the ball is large enough for the faster terminal estimate. We can then pay for global mixing and go straight to the diameter bound. This alternative never has to fund the middle steps as well.

## From two letters to three

The [supplement](two-letters.pdf) ([TeX](two-letters.tex)) gives this part of the argument in full. The [Lean version](../Improved/TwoToThree.lean) proves expansion first, then [deduces transport](../Improved/FourRadius.lean). The supplement considers concentric balls directly. Both proofs need only a power of $L$ in the radius and $O(L^{3/2}\log L)$ pins.

Failure gives a pair of nearly coincident directed graphs respected by short words fixing one letter. A law on pairs gives too little randomness to test both endpoints of an edge and a third vertex at once. Instead track the set of possible images of each point under short words fixing the pins.

* [Compose graphs](../Improved/AxisGraph.lean) to obtain degrees of order $n/s$ and [construct a set](../Improved/FindSets.lean) of size about $s^2$. Intersect a relabelled copy of this set with rows of two relabelled graphs. For distinct row indices the second moment of the intersection size is bounded. A final common relabelling of the two graphs is important in that calculation.
* If $N$ points have at most $M$ possible images each, these [intersections](../Improved/SquareStep.lean) give order $N^2$ points with $O(M^2)$ images each, as long as $N$ is at most a small multiple of $s$. Start with sufficiently many pinned points. After $O(\log L)$ steps and one further union of rows, a positive proportion of all points have at most $n/\sqrt s$ images each.
* [Repeat](../Improved/Amplify.lean) with independent relabellings. Intersecting the lists leaves very few alternatives to a fixed point on nearly all letters. In the [last step](../Improved/Screen.lean) a random intersection of rows then singles out enough fixed points to rule out every move.

The [lift to the original group](../Improved/Lift.lean) also matters for the subsequent blocks. On the complement of the previously pinned letters take as generators restrictions of words of length at most $2n$ fixing those letters. The required witnesses already have length one in this set. Consequently the argument on the remaining $m$ letters uses words of length at most $2m$ for this part, lifting to at most $4mn$ steps.

## From three letters to four

Continue with the law on triples. The [next step](../Improved/FourRadius.lean) is slightly easier, since one draw can now test a vertex and two of its neighbours together.

Suppose that no short nonidentity element moves at most a quarter of the letters. Short here means length at most $2n$. Let $r=n^{2.03}$. If four-letter transport at radius $n^{2.04}$ fails, the [clipping argument](../Improved/WideSlice.lean) gives nested loopless digraphs $G\subseteq H$ on the letters, a prefix $P$ of size two and a degree bound $1\le d\le 0.51n$. The in- and out-degrees in $H$ are at most $d$, while $|G|\ge (1-2/L^2)nd$. Every word of length at most $3r$ fixing $P$ sends $G$ into $H$. The inverse square logarithm costs a polylogarithmic factor in the word length. The [radius calculation](../Improved/FourRadius.lean) absorbs it.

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

Run the tasks for all distinct $x,y$ using a common sequence of trials. Each pair may skip any trial. Each unfinished task can advance with probability at least an absolute constant $p>0$, whatever stages the others have reached. Give a task with $j$ stages remaining weight $2^j$ and a finished task weight zero. Some trial reduces the sum of weights by a factor at most $1-p/2$. Initially its logarithm is $O(L)$, so [after $O(L)$ trials](../Improved/SharedTrials.lean) all pairs are finished. This uses only $O(L)$ pins. Their images cost $O(L^2)$ in log volume, contradicting $E(n)\ge L^{2.9}$ by the pigeonhole principle.

## Paying for the powers just once

There are two uses of powers of a permutation. In the prediction argument we want the cycle colours of an element $w_0$, and we will use its first $n^2$ powers. In the centraliser argument it helps first to replace $w_0$ by $w=w_0^b$, removing prime factors common to almost all the periods. One can use **different elements in the two arguments**. Indeed every point of period $d$ for $w_0$ is fixed by $w^d$. The image estimate for sets fixed by $w^d$ therefore applies to the original colour class. This observation in [Powers.lean](../Improved/Powers.lean) saves a factor $b$ on the first family.

Set $N=\lfloor n^{2.001}\rfloor$ and let $m$ be the largest number of fixed points of $w^a$ for $1\le a\le N/b$. The element $w_0$ was chosen with order larger than $N$, so all these powers are nonidentity. We may suppose

$$
              n^{1/2}\le m\le n^{.804}.
$$

The [lower bound](../Improved/Palette.lean) uses the periods. For the upper bound we use the fixed-point exit. Outside a negligible set every new period is at most $m/b$, and each period class has size at most $m$. Thus [the two parameters are linked](../Improved/SignalCost.lean) by $bn\le2m^2$.

### Shorter segments

Write $M=\log m$ and $x=M/L$. We need at least $10^{-8}n$ letters whose $w$-period is at least the test length $t$. We also need a cap $m/H$ on the sizes of the period classes, outside at most $10^{-6}n$ letters.

* If possible take $t=\lceil 8Mn/m\rceil$ and $H=2$. Two periods up to $m/b+1$ fit in the budget, including the preliminary $b$.
* Otherwise take $t=\lceil .688Mn/m\rceil$. Use $H=4$ for $x\le.667$ and $H=5$ for $x>.667$. The failure of the long test leaves few letters with period as large as $\lceil 8Mn/m\rceil$. For $T=\lceil 8Mn/m\rceil$, the bound on $bn$ gives

$$
        bT^H\le 2(9L)^H n^{H-1}m^{2-H}\le N.
$$

For $H=4$ the exponent before the logarithms is at most 2. For $H=5$ it is at most $4-3\cdot.667=1.999$. In either case, if there were $H$ classes above the cap among the shorter periods, the product of those periods would give more than $m$ fixed points. The remaining exceptional classes together have at most $m$ points. See [Choice.lean](../Improved/Choice.lean).

The [cover of short periods](../Improved/Cover.lean) is needed in the second case. The [factorial estimate](../Improved/PrimorialBound.lean) gives $\log\prod_{p\le s}p\le 1.112s+10^{12}$. Take batches of width $A=\lceil.528 L\rceil$ with fee $\lfloor.81A\rfloor+10^{16}$. The dyadic cutoff $h$ is between $.0005L$ and $.001L$. With $bt\le18Lm$ the [total cost](../Improved/Budget.lean) of any one modulus is at most

$$
      bt\,2^{8h}4^{2\,\mathrm{fee}(A)}
         \le n^{.805+.008\log2+.856\log4}<n^{2.001}.
$$

Each modulus covers at most $m$ letters. By the [number of moduli](../Improved/SlotPrice.lean) their union covers at most the fraction $.689x(4.551-3.59x)\le.995$ of all letters. This is why shortening the test to $.688Mn/m$ is useful.

### Why a rare correct reading suffices

Let $U$ consist of words of length at most $6r$ centralising $w$. Choose a power attaining $m$ and let $F$ be its set of conjugates by words in $B_r$. The record for $(a,c,u)\in U\times U\times F$ and independently drawn masks $W,V$ is

$$
                    Z=aVcWuW^{-1}\in B_{18r}.
$$

The masks are known to the decoder. At a letter $i$ on a sufficiently long cycle the right test tries to determine $ci$ from the period colours of $Z$ and $V$ applied to a candidate along the segment. Given $c$, the left test tries to determine $ai$ by comparing candidates with $Z(Vc)^{-1}$. On success each answer is unique at $i$.

Suppose only that for each input and each such $i$, both answers are read correctly with probability at least $n^{-.094}$. Fix the masks. Inside each record, two distinct inputs can both succeed on fewer than $n^{.804}$ common letters. Indeed the two right words agree there. If the right words coincide, the two left words agree there. If both words coincide, the record determines $u$. Otherwise apply the fixed-point bound to the quotient of the distinct words.

Write $I=|U|^2|F|$ and $D=|B_{18r}|$. By [packing the success sets](../Improved/Lucky.lean) in each record and summing, the total number of successful input-letter pairs is at most

$$
                         I n^{.902}+Dn^2,
$$

where $2\cdot.902=1+.804$. On averaging over the masks the same count is at least $10^{-8}I n^{.906}$. Hence $I\le n^2D$ for sufficiently large $n$. In particular the true tests can be quite unlikely to pass. The [cost of the list of inputs](../Improved/Recovery.lean) adds only $2L$ in logarithms.

### How to get the extra hits

For a fixed segment $T$ put $Z_0=|T\cap W\mathrm{Fix}(u)|$ and $R=tm/n$. In the short test take

$$
             j=\lceil.1615L+.221M\rceil,\qquad
             q=\lceil(.160L+.900M)/6\rceil.
$$

In the long test take $j=0$, $q=\lceil1.3M\rceil$. We want at least $6.05q$ hits before discarding heavy colours. In the short test this exceeds the mean.

Write $(z)_i$ for a falling factorial. Marking $i$ ordered hits uses just $i$ queries, so [the tuple law](../Improved/Stat.lean) gives $\mathbb E(Z_0)_i=(1\pm10^{-9})R^i$ for $i=j,j+1,j+2$. The point of marking $j$ hits is the identity

$$
 (z)_j(z-j-R)^2=(z)_{j+2}+(1-2R)(z)_{j+1}+R^2(z)_j.
$$

After weighting by $(Z_0)_j$ the centre has moved to $R+j$. The three moments show that at least $R^j/2$ of the expected weight lies in the window $|Z_0-j-R|\le .001R$. On that window apply the exponential tangent at $4R/3$ to each of the $j$ factors. This gives

$$
       (Z_0)_j\le R^j\exp\left(.039j+\frac{3j(j+1)}{8R}\right)
                     \le R^j n^{.093}.
$$

The last inequality follows from $R\ge .688M$ and $.5L\le M\le .804L$ by a quadratic estimate. On the window $Z_0\ge j+.999R\ge6.05q$. So the correct right candidate gets the required hits with probability at least $\tfrac12 n^{-.093}$. The [weight calculation](../Improved/Tilt.lean) uses only these three moments. In particular there is no assumption of independent hits.

Conditionally on any successful $W$, the new mask $V$ leaves at least $6q$ right hits except with probability at most $.001$. The true left test asks for only 12 hits. Its failure probability is at most $.01$ for every fixed $W$, by the [ordinary second moment](../Improved/Hits.lean). The two conditional estimates can be added.

For a wrong right candidate discard the possible overlaps and graph matches, at most 108 positions except on events of probability $O(1/n)$. On the disjoint pairs the [truncated exponential moment](../Improved/Moment.lean) uses base $1+a$, with $a=5$ in the short test and $a=1$ in the long test. The [parameter check](../Improved/Trial.lean) gives

$$
         (6q-108)\log(1+a)-1.03aR/H\ge M+.098L .
$$

The wrong left test needs 12 graph matches and has probability $O(1/n)$. Since $m\le n^{.804}$, these estimates let us [sum over all possible wrong answers](../Improved/Decode.lean), at most $m$ on either side. This leaves the claimed joint success probability $n^{-.094}$.

### From the count to a list estimate

The numerical proof allows [several short roots](../Improved/RootCount.lean) with the same power. Each multiplicity costs $O(L^2)$ in logarithms, small compared with $kL$ from the starting level onwards. In [ShortPrices.lean](../Improved/ShortPrices.lean) a third such factor covers the $n^2$ cost from sparse decoding. [PriceLogs.lean](../Improved/PriceLogs.lean) absorbs all of these using $2\exp(2.01\Delta)$ for the image-list bound, where $\Delta=E(18r)-E(r)$. The nontrivial point is that this bound is independent of the number of positions in the list.


## Using progress on overlapping intervals

Set $\delta=5.8\cdot10^{-6}$. We can finish once $E(r)\ge n^\delta$. We can also finish if some short nonidentity word fixes at least $n^{0.804}$ letters. Write $K(r)$ for the largest level at which $B_r$ supports a law of the required precision. Under consideration here are only radii beyond the start of the power family, so $K(r)$ is positive. The functions $E$ and $K$ are nondecreasing and $K(r)\le E(r)$.

The two scales are different. We measure volume at $r$ and $18r$, but a level increase may require a radius as large as $18^6 r$. The [moving sum](../Improved/Moving.lean) lets us use both improvements in one step. Put

$$
       P(r)=88150\log E(r)+14100\sum_{i=0}^5\log K(18^i r).
$$

Then

$$
   P(18r)-P(r)=88150\log\frac{E(18r)}{E(r)}
                +14100\log\frac{K(18^6 r)}{K(r)} .
$$

In particular we charge just $\log18$ for this step. Five terms in the sum cancel. A level gain at any one radius can contribute only once.

### How much progress is enough?

Write $k=K(r)$ and let $z=30400(E(18r)-E(r))/E(r)$. For $z\ge1$ the first term alone pays for the step, since $88150\log(1+1/30400)>\log18$. For $0\le z<1$, we use the [promotion estimate](../Improved/Promotion.lean) with

$$
   s=(3.6+38.4z)10^{-6},\qquad a=(833-813z)10^{-6}.
$$

It gives $K(18^6 r)\ge \lfloor(1+a/4.01)k\rfloor$. As $k\ge10^8$, rounding retains at least $99$ per cent of the increment. The choice of $s$ makes the prediction list wider as $z$ increases. Consequently the available increment $a$ becomes smaller, just when we can rely more on volume growth.

For $0\le u\le .001$, use $\log(1+u)\ge .999u$. The increase in $P$ is at least

$$
  .999\left(88150\frac{z}{30400}
           +14100\frac{.99a}{4.01}\right) > 2.895 > \log 18.
$$

The middle expression is affine in $z$, so the two endpoints suffice. The [calculation in Lean](../Improved/Moving.lean) proves this for every real $z$ in the interval.

### Why the promotion estimate applies

The list bound uses $\Delta=E(18r)-E(r)$. In both the training step and the count of possible records, the word recovering the inputs from the outputs is the inverse of a single training word. It still lies in $B_r$. Thus the [centraliser estimate](../Improved/PriceLogs.lean) at radius $r$ suffices. It also gives $\Delta\ge kL/5$. When $z<1$ this implies $E(r)\ge6000 kL$. The [two budgets](../Improved/Bill.lean) use this estimate.

Here are the main parameters from [Scales.lean](../Improved/Scales.lean). On a suffix of length $q=\lfloor k/4\rfloor$ the next level may extend $a q$ letters beyond $k$. The prefix is recorded exactly for the sparse part and by prediction for the bounded part. The allowed losses in log fibre size as fractions of $E(r)$ are $0.00034$ and $0.066$ respectively. For the bounded part we use the tuple tail at threshold $n^{-(1-.238)h}$ with saving $n^{-.009340h}$. For the sparse part the analogous threshold parameter is $(16778-14230z)10^{-6}$ and the saving parameter is $(911-813z)10^{-6}$. The [moment estimate](../Quantitative/Multiscale.lean) uses power $.0567$ and the [first truncation](../Improved/AtomCollision.lean) uses the separation bound for two distinct words. The test on a single face and the count of inputs are explained below.

For a debit $\theta$ we apply the [iteration of the tail estimate](../Improved/Tax.lean) with a fresh set of size at least $\exp((1-\theta-.0001)E)$. The charge at each stage permits $(\theta+.0003)(m+1)\le1$. Thus the two cases allow $m+1=1551$ and $15$, respectively, with the larger number for the sparse case. The [verification](../Improved/Scales.lean) uses these lengths to reach the two stated savings.

### Stopping the moving sum

To use the potential bound at $r$, check first whether we can already finish at $18^5r$. If we cannot, then $E$ and all six values of $K$ in the potential are below $n^\delta$. Thus

$$
      P(r)\le (88150+6\cdot14100)\delta L=1.00195L\le 1.002L .
$$

The last step and the five extra factors of 18 cost at most $18^6\le n^{.001}$. This accounts for the whole middle range.

## Three conjugates for the first large orbit

In the [fixed-point argument](../Quantitative/Broad.lean) it helps to use fewer generators. The [path experiment](../Improved/Trio.lean) uses generators numbered 0, 1 and 2. At alternate steps it always uses 2. At the other steps it tosses a fair coin to choose 0 or 1. An experiment with $L'$ coins now has length $2L'$. The one-path estimate still applies since adjacent generators are different. Two different strings still have a last differing step, and identical strings cost $2^{-L'}$ as before. Doubling the length fits the initial tuple law.

Starting with $n^{.804}$ fixed points, the three conjugates leave at least $n^{.411}$ common fixed points and have a large orbit on pairs. [One further conjugate](../Improved/Branch.lean) joins the pair orbits. This leaves at least $n^{.214}$ common fixed points, with at least $n^{.802}$ fixed by the distinguished generator inside the large orbit. The inequality $.213+.802=1.015$ provides room for the final intersection in the recursion. The overlap check uses at most 1,250 pairs, with at most 5,000 queries on any branch.

## Two savings in the middle

**Count the inputs after reading the outputs.** The training list $D$ has length $u$ and takes values in the period class $F$. In the notation of [the record](../Improved/Packets.lean), the entries $Q,T$ already determine $YD=QT$. The list bound for that output leaves at most $J=2\exp(2.01\Delta)$ choices of $D$, since $Y^{-1}$ is short. Thus recording $D$ costs $\log J$ after conditioning on the displayed quantities. Relative to the $|F|^u$ equally likely training lists the net charge per trial, including the other entries of the record, is at most

$$
                \Delta+\log J+u(\log n-\log |F|).
$$

This is useful because $|F|\ge n^{.499}$. The [budget for two trials](../Quantitative/WideForecast.lean) now allows a training list of length just over $\theta E/(2\cdot .51L)$ for the chosen debit $\theta$.

**Average one of the two factors.** The squared matrix norm for a bounded suffix has a contribution from the large entries of each tuple transition matrix. Bounding all four function values separately costs the fourth power of the maximum. Instead [average the square on one face](../Improved/OneFace.lean) over the outer tuple law. This requires only the $q$ entries of that face and $\min(p,k-q)$ of the $p$ tests on the prefix. Thus we can keep the full prefix except for the excess $p+q-k$ if positive. The two remaining factors cost only the square of the maximum. The [calculation](../Improved/DenseBill.lean) uses this to increase the relative size of the next tuple level.

## The main remaining cost

Unless the small-support or larger-volume argument finishes sooner, transport and a local law take us to at least $n^a$ letters for $a=5799/10^9$. The last stage passes to a third of the letters and uses the whole-group theorem. For a positive walk, the comparison of the 255th and 256th powers permits the [number of steps](../Improved/Factor.lean) to be bounded using $2.012\log(1/a)$ in the exponent. [`Fast.end_cost`](../Improved/FastEnd.lean) converts the walk to short words, taking a square root and paying also for the logarithm of the group order. The radius cost here is $n^{12.653}$ after rounding, plus the $n^{0.01}$ factor to reach the law. In the [fixed-point exit](../Improved/FixedCost.lean), retaining the lower bound $n^{.97}$ for the fixed-set size during descent limits the word-length multiplier to $n^{.24}$. This keeps the alternative exit within the same budget.

Each improvement to $\delta$ must be balanced against the cost of reaching that level. With the other estimates unchanged, multiplying $\delta$ by a factor $b$ saves about $\log b$ in the last stage and multiplies the middle cost by $b$. A bound near 2 would require changes to the argument at both ends as well as in the middle.
