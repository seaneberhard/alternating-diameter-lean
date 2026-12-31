# Alternating group diameter below five

The final result is a uniform $C n^{4.798}$ bound for words in any generating set and its inverses. There are three stages in this guide.

* First we pass from words to a normalized vector and explain the tuple argument for a short word of large order.
* We then extract restrictions on the vector in the absence of such a word.
* Starting at **Closing up the short conjugates**, those restrictions lead to two commuting normal closures and ultimately to the contradiction. The last five sections explain the conjugacy tests, the double count and the final tree.

The main estimate for large degrees and the conclusion about words are in [OrbitPins/Diameter](OrbitPins/Diameter.lean). This guide takes the inputs from the growth theorem as given. The direct assembly discharges them with the separate growth project.

## Start with the original generators

Write $A=A_n$, and let $S$ be any generating set. In the graph under consideration one step can multiply by a member of $S$ or by its inverse. No distribution on $S$ is part of the statement. In particular, the proof does not assume a positive lower bound on the mass of a generator.

Take an arbitrary vector $\xi$ in a finite direct sum of copies of the real regular representation $\rho$. Its displacement function is
$$
 D(g)=\|\rho(g)\xi-\xi\|.
$$
Normalize by requiring $D(s)\leq 1$ for every $s\in S$. A short word then has small displacement. The reverse implication for a particular vector would be false. For instance, a constant vector has zero displacement everywhere.

The point of using **every** normalized vector is that the terminal comparison can convert information about them into a word bound. For our application of this comparison it suffices, for each such vector, to have one of the following two conclusions for a number $b$.

1. Every three-cycle has displacement at most $n^{b-1/2}$.
2. For some $x$ between $0.024$ and $1/2$, one can reach a tuple trace at height $x$ at root mean square displacement at most $n^{b+\log x}$.

Here and below $\log$ is natural. A trace at height $x$ means that for some integer $t\geq n^x$, with $t\leq n$, the walk on ordered distinct $t$-tuples has trace at most two. The law of a step is the law of an independent quotient of two samples of one probability measure. This positivity is useful when shortening a tuple. The law may depend on the test vector.

The two conclusions are packaged as **Goal** in [OpeningTests](Ten/OpeningTests.lean). The Lean theorem **fromInput** in [WordBound](Endpoint/WordBound.lean) uses a squared budget, so its input exponent is $2b$. The output exponent is
$$
 (2b+1)/2+0.0001=b+0.5001.
$$
The comparison works for all sufficiently large degrees. The proof of **allSizes** absorbs the remaining degrees into one absolute multiplier. It also supplies the list of generators and inverses that represents each element.

## What a bad vector would give

Assume the two conclusions fail for a fixed normalized vector. The set of elements with displacement at most one contains $S$ and therefore generates $A$. We can apply the growth estimate to that set. The growth estimate says that until the word ball fills the group, its logarithmic size at radius $R\geq 1$ is at least $c(\log R)^{15/4}$ for an absolute $c>0$.


## A word of order greater than the degree

As a first step toward $4.798$, suppose that a word of length at most $n^{0.100}$ represents an element $g$ of order greater than $n$. This includes the case where a generator itself has order greater than $n$.

The argument starts by assuming that a normalized vector fails both tests, for $b=4.2979$. The word bound gives $D(g)\leq n^{0.100}$. The opening now bounds each period class by $n^{0.511}$. If $1\leq i\leq n^3$, the number of fixed letters of $g^i$ is the sum of the sizes of the classes with period dividing $i$. The uniform divisor bound makes this less than $n^{0.5265}$ for large $n$. Taking $i$ equal to the order would give $n$ fixed letters. This explains how we obtain order greater than $n^3$ using only order greater than $n$. See **ordersAndPowers** in [Reduction](FromWord/Reduction.lean).

Six successive fixed-point tests at radius $n^{1.075}$ improve the period bound to $n^{0.5069}$. The opening law at this radius has a cost which we can largely recover. Here is **retune** in the same file. For some $0\le\beta\le0.17$ there is an accurate starting law at $R_0=n^{1.0005+\beta}$. At that very radius we already have
$$
             \max(1,\log |B(R_0)|)\ge n^{\beta/5}.
$$

Suppose we have the preliminary law at exponent $1.00001+u$, starting with $u=0.075$. Put $x=0.45u$. A short noninvolution with at least $n^{0.50000002+x/2}$ fixed letters gives a trace at height $x$ for a cost exponent at most $1.0003+5x$. Indeed $u+2.734494x\le5x$. Counting the trace gives the assertion with $\beta=5x$. If there is no such noninvolution, the improved pair estimate has exponent $1.00000104+x+a$ with $0\le a\le0.052596$. When $a\ge x$ the log-volume bound $6n^a\log n$ gives the assertion with $\beta=2a$. Otherwise we replace $u$ by $0.9u$. After 70 such steps we can take $\beta=0$. The finite list of values of $u$ is independent of the degree, the vector and the generators. See **payOrImprove** and **paidStart**.

## A change of units

For the training argument divide $\xi$ by $n^s$, where $s=1.0005+\beta$ and $L=\log n$. Write $d(g)=n^{-s}D(g)$ and
$$
 B(r)=\{g:d(g)\leq r\},\qquad U(r)=\log |B(r)|.
$$
The auxiliary word metric in this part uses the whole group as alphabet. Each element then costs at most one letter. For $r\geq1$ the auxiliary word cutoff is automatic, and the ball is exactly the displacement ball just defined. This is checked in [Combined](FromWord/Combined.lean). The original generating set is still the one used in the terminal comparison.

A training state has radius $r$, volume $U=U(r)$, and an integer level $k$ on which we have an accurate tuple law. That accuracy implies $k\leq U$. The initial radius is $\exp\sqrt{\log n}$. Fix $M=10^{120}$.

* If $U\geq n^{0.0241}$, a volume test applies.
* If $B(Mr)$ contains a nonidentity permutation fixing at least $n^{0.545}$ letters, a fixed point test applies.
* Otherwise we promote the state to a new one. Each promotion multiplies the radius by at least two. Neither the level nor the volume decreases.

The problem is to bound $Mr$ right up to the first successful test. The multiplier $M$ covers the radii used inside a promotion.

We now measure radius in units of $R_0$. Write $x=2\omega-1$, where $\omega$ is the period bound on the finite mesh. The period argument up to height $y\le x$ costs at most $1.0003+\beta+2.735y$. After counting we have
$$
                    U(n^{2.735x})\ge n^{x-0.000002}.
$$
This second estimate may concern a larger ball than the starting ball.

In [Progress](FromWord/Progress.lean), **nextSlow** maintains the inequality
$$
 \log r \leq \sqrt L+\log M+2.735xL+
 42\max(0,\log U-(x-0.000002)L)+8.1\log k .
$$

## The alternative at a centralizer

A promotion based on the tuple estimates normally proves
$$
 \log(r'/r)\leq G\log(U'/U)+H\log(k'/k).
$$
The coefficients $G,H$ depend on the column in the training table. A column specifies how many powers of $g$ the radius allows. The proof compares many lists of products involving these powers. Each row of the column either gives the increase above or provides a law at the next intermediate tuple size. Completing the column supplies the required increase via the change in tuple size alone.

The improved estimates for the lists need an additional bound. Certain cosets of the centralizer of a power $g^j$ must have small intersection with the ball used for that test. Here is the reason one can impose this bound once both the radius and the volume are large enough.

Suppose the intersection is too large. Translate by the inverse of one of its elements. This gives many elements commuting with $g^j$ at a cost of at most a factor two in radius. The bounds on the numbers of letters of each period of $g$ guarantee sufficiently many long orbits of $g^j$. An element commuting with $g^j$ has its action on an orbit determined by the image of one letter. The marker argument exploits this fact, together with the small tuple law from the opening, to build many distinct products. This is where we use the absence of the fixed point exit. A nonidentity element agreeing with the identity on too many letters would already have ended the argument.

The resulting ball is larger by a power of $n$ **in log-volume**. This is enough to pay for the increase in radius even with the tuple law unchanged. Thus a large centralizer intersection itself gives a promotion. For the proof see [LowerMarkers](Refine/LowerMarkers.lean), [LargeSlice](Refine/LargeSlice.lean) and **guardOrJump** in [Jump](FromWord/Jump.lean).

## A common factor in the list count

Part of the data recorded in a promotion consists of $t+2$ permutations. They have the form
$$
 Q_i=a_i g^{j_i} h^{-1},
$$
where $d(a_i)\leq r$, each shift $g^{j_i}$ has displacement at most $10^{-80}r$, and the same $h$ occurs in every entry. The direct estimate puts every $Q_i$ in an enlarged ball $B$. Pay this cost for one distinguished entry $Q_*$. Once it is known, every further entry can be recorded by the quotient
$$
 Q_i Q_*^{-1}=a_i g^{j_i}(a_*g^{j_*})^{-1}\in B(2.01r).
$$
There is no need to recover $h$ from these data. With $D$ possible shift labels, the number of records is therefore at most
$$
 D^{t+2}|B|\min(|B|,|B(2.01r)|)^{t+1}.
$$
This is **bill** in [SharedHeader](Refine/SharedHeader.lean). It bounds the cardinality of the actual family of records, even when some of their entries coincide. We use the absence of a successful promotion at radius $2.01r$ to bound the smaller ball, which is why the minimum allowed factor of growth in radius is now two.

## Recentring the stabilizer count

Let $T$ be a list of possible images of a tuple $x$ under the ball of radius $r$. Suppose $u^d$ fixes each image in this list. We iterate the map $a\mapsto a^{-1}u^{jd}a$ using the bound on centralizer cosets. The following choice of centre lets us use representatives of all the images without paying the full radius at each step.

Write $z$ for the scaled test vector. Choose $Y_y$ at distance at most $r$ with $Y_y x=y$ for every $y\in T$. Let
$$
 \eta=\frac1{|T|}\sum_{y\in T}\rho(Y_y^{-1})z,\qquad
 \|\eta-z\|^2=(1-b)r^2.
$$
We have $0\le b\le1$. The variance identity gives
$$
 \frac1{|T|}\sum_{y\in T}\|\rho(Y_y h)\eta-z\|^2
 \leq\|\rho(h)\eta-\eta\|^2+br^2.
$$
See **centre** in [Centre](Refine/Centre.lean). Retain a fraction $10^{-4}$ of the images with squared distance at most $1.0002$ times the upper bound. The retained set may depend on $h$.

The first step is to obtain many stabilizers near $\eta$. For $g$ in the ball of radius $r$, put $u_0=\rho(g)z-z$, $e=\eta-z$ and $f=\rho(g)e$. With $z'=z-e/3$ the two squared distances from $\rho(g)\eta$ and $\rho(g^{-1})\eta$ to $z'$ add up to
$$
 \|u_0+f+e/3\|^2+\|e-u_0+f/3\|^2
 =\frac83\|u_0\|^2+\frac{32}{9}\|e\|^2-\frac23\|u_0-(f-e)\|^2 .
$$
Here we used $\|e\|=\|f\|$. Consequently, for at least half the elements of the ball the squared distance to $z'$ is at most $(4/3+16(1-b)/9)r^2$. This is **orientation** and **half** in [Symmetry](Refine/Symmetry.lean). Within each fibre of $g\mapsto gx$, a second use of averaging produces a positive fraction of differences fixing $x$, with squared displacement at $\eta$ bounded by $1.416^2$ times this quantity. It is at most $(6.25-2b)r^2$.

At round $i$ we use the stabilizers $h$ with squared displacement at $\eta$ at most $F_i r^2$, where $F_i=6.25(2.004)^i-2b$. For each retained image put $a=Y_yh$. A short power argument gives some $1\leq j\leq10000$ with
$$
 \|\rho(a^{-1}u^{jd}a)\eta-\eta\|
 \leq 1.415\|\rho(a)\eta-z\|+10^{-5}r.
$$
The conjugate fixes $x$, and the right hand side is at most $\sqrt{F_{i+1}}r$. The auxiliary word length is tracked separately in [Shift](Refine/Shift.lean). Each $a$ determines both $y$ and $h$. To recover them from the conjugate we pay for $j$ and one centralizer fibre, as in [Count](Refine/Count.lean).

Finally multiply the stabilizers by representatives of the original orbit. This restores the orbit factor spent at the beginning. After $N$ rounds a radius of $(2.5\,(1.416)^N+4)r$ suffices in the original metric. See **oriented**, **volume** and **estimate** in [Volume](Refine/Volume.lean). The number of rounds is chosen separately for each column.

**Which period bound belongs in the prediction step?** The fixed point exit tests every nonidentity element of a ball. It uses $n^{0.545}$. The prediction step only needs the cardinality of one period class of the particular element $g$. We already know that every class has size at most $n^\omega$ with $\omega\le 0.50691$, so $n^{0.507}$ suffices. The bound is supplied explicitly to **forecasts** in [Step45](Formation/Step45.lean).

For a shift range of size $n^\delta$ and $t>0$ auxiliary samples this gives the exponent
$$
 \beta_{\mathrm{list}}=\delta-0.507-\frac{1-\delta+0.00005}{t}.
$$
The test on false predictions contains a factor $n(n^{\beta_{\mathrm{list}}})^t(n^{f-\delta})^{t+1}$ for a period class of size $n^f$. Its exponent is at most $f-0.00005$ because $f\le0.507$. A larger list exponent reduces the price of recording the wide tests. The matching estimate for the initial records uses $\max(0,1-\delta-i(\delta-0.507))+i\beta_{\mathrm{list}}$. See [PeriodPrices](Refine/PeriodPrices.lean).

Since $1.0005-0.100>0.90$, the powers $g^i$ for $i\leq10000n^\delta$ have scaled displacement at most $10000 n^{\delta-0.90}$. We may use the column $\delta=0.90$ as soon as the gates are met.

## Why the square of the law suffices

For a symmetric law $P$ and an ordered tuple level $K$, write $N_l=(n)_l$. At every $l\le K$ require the transition probabilities for $P^2$ to differ from $1/N_l$ by at most $n^{l-1.105K}/N_l$. By symmetry, the diagonal error bounds the squared norm of each centred column of $P$. Conversely the column bound gives the transition bound by Cauchy–Schwarz. This is [Six.Column](Formation/Step40.lean).

Here are the two uses of the law that require care.

* **Counting.** For a set of tuples $T$ suppose that each tuple has at most $M$ images in $T$ under $B(r)$. The law $P$ places at least $0.001$ of its mass on $B(r)$. On summing the mass arriving at $T$ over all possible starting tuples we obtain at least $0.001|T|$. Cauchy–Schwarz on the possible pairs gives an upper bound of $\sqrt{2M|T|}$ since the sum of squared entries landing at any target is at most $2/N_K$. Hence $|T|\le 2\,000\,000\,M$. Taking $T$ to be all tuples controls the volume of the ball. Restricting to tuples in one period class gives the required estimate for the prediction step.
* **Conditioning.** When two draws from a law at level $b k$ provide the mask, at most $i\le bk/2$ prescribed images are needed for each draw separately. A single entry of the centred column has absolute value at most $\sqrt{n^{i-1.105bk}/N_i}$. Thus the relative error is at most $n^{-0.05bk}$, with room to spare. We can condition on these images using the two draws from the same law. Their radii add, so the price at radius $sr$ is now $(2s+2.01)r$. The case $p=1/2$ uses two draws from the original law.

For the fourth moment, put $\Delta=P-U_0$, where $U_0$ is uniform on the group. The square being estimated is a sum over the images of a second tuple $Q_2$. After expansion, sum over these images first. For two integration variables $v,w$ of law $\Delta$ this leaves the condition $v^{-1}Q_2=w^{-1}Q_2$. Put $g=vw^{-1}$. The condition says $g^{-1}Q_2=Q_2$. The overlap in the first tuple is also a function of $g$. Relabelling the variables in the inner product gives
$
    \langle \varphi\circ v,\varphi\circ w\rangle
      =\langle \varphi\circ g,\varphi\rangle .
$
Consequently the main term integrates against $\Delta*\Delta=P^2-U_0$. The error of the mask estimate is bounded using $(P+U_0)*(P+U_0)=P^2+3U_0$ against a nonnegative integrand. This explains why the earlier conditioning on an individual image of $Q_2$ is unnecessary. The identities and the resulting fourth-moment bound are in [Relative](Formation/Relative.lean).

Let the suffix length be $q$ and put $j=|Q_2|$. With $d$ positions marked and $d+j+4q\le K$, the saving in the exponent is at least
$
 0.4755d+1.105K-(d+j+4q)
 \ \ge\ 0.4755(K-j-4q)+0.105K .
$
This suffices since $q\le0.0975K$. For more marks the positive majorant uses the conditional square bound. See **costs** and **cheap**.

Finally suppose $PC$ damps the squared norm on centred functions by a factor $n^{-\gamma k}$ through level $t$, where $C$ denotes the symmetric law on the original ball. The amplified law is $P((PC)(CP))^hP$. For $K\le l\le t$, the squared norm of the initial column is at most $2/N_K$, by projection to the first $K$ positions. For smaller $l$ we have the stronger graded bound above. In either case the new column, after centring, has squared norm times $N_l$ at most
$
     2n^{l-K-2h\gamma k}.
$
We therefore need $2h\gamma k\ge 1.105t-K+\log_n 2$. The spare $0.0005k$ in [Step07](Formation/Step07.lean) covers rounding. The resulting integer $h$ controls the radius in [Step41](Formation/Step41.lean). At the eventual volume exit [Retained](Refine/Retained.lean) uses $P^2$ itself, paying a factor of two in radius inside the existing allowance.

## Summing the training costs

In the first eleven rows the original law at level $k$ drives the averaging. The last of these rows supplies an auxiliary law on $\lfloor1.215k\rfloor$ letters at cost $14.5r$. We use this law to drive the next estimate. Its output is a law on $\lfloor1.43k\rfloor$ letters at cost $159r$. A further application gives $\lfloor1.68k\rfloor$ letters at cost $1750r$. These radii are all small relative to $Mr$.

How can we afford them? The higher costs are needed in the proof of the estimates for a single step. The final averaging goes back to the original law. The law on $\lfloor1.68k\rfloor$ letters now supplies the estimates for the tests of the last row. The output has level at least $1.30499k$ and radius factor $8.61$. What matters is $8.61<1.30499^{8.1}$. If some row cannot be completed, we have to show that the increase in $U$ already pays for the radius in use at that point.

The length estimate explaining this separation of roles is [Six.AmplifyLength.weighted](Formation/Step41.lean). When the driving law has root mean square cost at most $Rr$, the support bound for auxiliary word length, in the units of the argument, becomes $2((h+1)R^2+h)r^2$. The mean square displacement is at most $2.415((h+1)R^2+h)r^2$. Indeed the walk $(\mu^2C^2)^h\mu^2$ interleaves $h+1$ pairs from the driving law $\mu$ with $h$ pairs from the original ball law $C$. The choice of $R$ is checked in **driving**. The input to the moment estimate on $K$ letters has $K=\lfloor1.215k\rfloor$ and then $K=\lfloor1.43k\rfloor$ on the two expensive steps, and $K=k$ on the last step. The attenuation estimates retain $k$ as the unit throughout. See [Step07](Formation/Step07.lean), [Step11](Formation/Step11.lean), [Step39](Formation/Step39.lean), [Step41](Formation/Step41.lean) and [Step45](Formation/Step45.lean).

There is one opening column, followed by eleven choices of column indexed by $\delta=0.90,0.91,\ldots,1$. In the opening column the coefficient of $\log(U'/U)$ is $42$ and the coefficient of $\log(k'/k)$ is $8.1$. We can pass to the other columns as soon as
$$
 \log U\ge(x+0.000011)L,\qquad
 \log r\ge\sqrt L + 0.00059 L ,
$$
where $x=2\omega-1$ as above. The two conditions let us control centralizers and keep the change in shifts small.

To each later column $i$ attach a slope $a_i$ between zero and one, and a constant $b_i$. The invariant in [FromWord/Progress](FromWord/Progress.lean) is the entire set of inequalities
$$
 a_i\log r+\beta L \le b_iL+10.20\log U+8.1\log k .
$$
For the transition to this invariant, suppose the volume condition has just become true. Before that step the excess $\max(0,\log U-(x-0.000002)L)$ was at most $0.000013L$. Thus $42$ times the excess was at most $0.000546L$. If the radius condition had yet to be reached, we can instead use its failure to bound the radius of the next state. At the switch, $xL\le\log U$ and $\beta L\le5\log U$. We can afford the term $2.735xL$ and also bound $8.1\log k$ by $8.1\log k+1.7\log U$. This uses $2.735+1.7+5<10.20$. The remaining terms fit because $0.0006 a_i\le b_i$ for every $i$.

Use a column of largest available slope. Its coefficients satisfy $a_iG_i\le10.20$ and $a_iH_i\le8.1$, so the current step pays for all slopes up to $a_i$. A centralizer increase also works since $0.00000065<10.20\cdot0.0000003$. For a steeper slope $a_j$ we can use $\log r'\le(u_i+0.00001)L$, where $u_i$ is the next threshold. The comparison
$$
 (a_j-a_i)(u_i+0.00001)\le b_j-b_i
$$
transfers the new inequality for $i$ to $j$. The table comparisons are checked in **priceBound** and **changePrice**. The choice and the induction are **column** and **nextFast**. The final column has slope one and gives
$$
 \log r+\beta L\le 0.02325622L+10.20\log U+8.1\log k .
$$
Just before a promotion $k\le U<n^{0.0241}$. The right hand side is at most $0.46428622L$, or $0.44727622L$ if $k\le n^{0.022}$. These bounds leave room for one more step and for the factor $M$. Restoring the original units cancels the $\beta$. The stopping radius in those units is at most $n^{1.4648}$, or $n^{1.4479}$ at low levels. Since each promotion at least doubles the radius, the process must stop. See [Closing](FromWord/Closing.lean).

## The two ways of stopping

If the volume test succeeds, we extend a tuple trace to height $0.024$. At low levels we start from scratch. At higher levels we retain the trace at height $0.022$ supplied by the law we have already constructed. The two costs are
$$
\begin{aligned}
 1.4479+0.012001+2.826074&=4.285975,\\
 1.4648+0.001001+2.826074&=4.291875.
\end{aligned}
$$
The middle terms are half the increase in height, with $0.000001$ added. See **paidTrace** in [TrainingVector](FromWord/TrainingVector.lean) and **volumeStop** in [Reduction](FromWord/Reduction.lean).

If a nonidentity element fixes at least $n^{0.545}$ letters, we can use the same test at every level. It reaches height $0.0899$ and then invokes the tail of the schedule starting there. The cost is at most
$$
 1.4648+0.455+2.734494\cdot0.0899+2.125464 <4.291096 .
$$
See **fullTest** and **trainingFixed** in [Reduction](FromWord/Reduction.lean). Thus both ways of stopping contradict failure of the test at $b=4.2979$. For a short word of order greater than $n$ we obtain the exponent $4.2979+0.5001=4.798$ from **diameter** in [Combined](FromWord/Combined.lean).

## What a counterexample would look like

The short-word argument can also be run in the displacement metric of a single vector. Suppose that the diameter exceeds $n^{4.798}$ for sufficiently large $n$. The terminal comparison then supplies a vector for which the conclusion at budget $4.2979$ fails. Write $D$ for its displacement. It is at most one on each generator and at most the word length on every product. Every $g$ of displacement at most $n^{0.100}$ has order $q\le n$, by the argument just given.

**Basic** in [Tests](Residual/Tests.lean) and **Later** in [Later](Residual/Later.lean) record simultaneous consequences for this same vector. An element of displacement at most $n^{1.285}$ other than the identity fixes fewer than $n^{0.541}$ letters. At displacement $n^{1.11}$ the threshold drops to $n^{0.533}$ for all nonidentity elements and $n^{0.519}$ for those with nonidentity square. For the first of the last two tests use height $y=0.0659$. First use the ordinary fixed-point estimate, then pass to height $0.1$ and start the accelerated estimate there. The total cost is at most

$$
  1.7578+\log(0.1/y)+2.064928<4.241 .
$$

Why can we use the accelerated estimate here? By **arrange** in [Auxiliary](Residual/Auxiliary.lean) there is a permutation $h$ with displacement at most $n^{1.111}$, order above $n^3$ and at most $n^{0.547}$ letters in each period class. To see this, take $h$ from the law at exponent $1.11$ with a little slack. A large period class would give a fixed-point signal for a power of $h$. Starting with the trivial bound on the period and applying this test three times, the successive pairs (cost exponent, class exponent) are $(2.112,0.61)$, $(1.722,0.551)$ and $(1.663,0.547)$. At height $0.1$ we need room for $1.111+0.547=1.658$ in the radius exponent. The radius at the **end** of the ordinary climb suffices. This is **delayed**, used by **afterFixed** in the same file.

Now let $d$ be a proper cycle length of $g$. The power $g^d$ is nontrivial. Initially $d\le n$, so $D(g^d)\le n^{1.100}$. Since $g^d$ fixes every letter in a cycle of length $d$, even one such cycle gives $d<n^{0.541}$. Thus the very same power satisfies $D(g^d)<n^{0.641}$ and is subject to the sharper tests. If it is an involution, then $q$ divides $2d$ and $0<d<q$, which forces $d=q/2$.

Each cycle length divides $q$, and the number of divisors of any $q\le n$ is at most $n^{0.0001}$ for sufficiently large $n$. Summing over the proper lengths bounds the total number of letters in shorter cycles by $n^{0.5331}$. Omitting $q/2$ lowers this to $n^{0.5191}$. See **properPeriod**, **sumPeriods** and **cycles** in [Cycles](Residual/Cycles.lean). In particular the stronger count covers all short cycles when $q$ is odd.

The condition **Witness** in [Obstruction](Residual/Obstruction.lean) is the failure of one of these three conclusions somewhere in the original word ball. A witness implies the bound with exponent $4.798$. The rest of the proof excludes the simultaneous obstruction.

## Closing up the short conjugates

Write $L=\log n$. Keep the vector obtained above and use its displacement $D$. Here the alphabet $W$ is symmetric. There is no requirement that it generate the full alternating group. Take a set of seeds $Y$. Let $Y_i$ consist of their conjugates by words of length at most $i$ in $W$, and let $H_i$ be the subgroup generated by $Y_i$.

If one layer adds nothing to the subgroup, then conjugating each generator by a letter of $W$ keeps it in the subgroup. The subgroup is therefore stable from that point onwards. If the sequence has not stabilized by level $h$, each of the first $h$ transitions admits a choice $g_i\in Y_{i+1}\setminus H_i$. Starting with $\{1\}$, replace a set $F_i\subset H_i$ by $F_i\cup g_i F_i$. This doubles its size. If $D$ is at most $A$ on the seeds and $R$ on the alphabet, all $2^h$ products have displacement at most $h(A+2hR)$.

Take $h=\lceil2n^{0.037}\rceil$, $A=n^{1.092}$ and $R=n^{1.055}$. The displacement is below $n^{1.13}$ for large $n$. The logarithm of the size of that ball is less than $n^{0.037}$, forcing stabilization. The same reasoning applies at $h=\lceil2n^{0.10}\rceil$, $A=n^{1.739}$ and $R=n^{1.639}$. See [Movement](Structure/Movement.lean) and [Radii](Structure/Radii.lean). Applying this result to the stabilizer of a point proves the first movement assertion for every group action. [Fixed](Structure/Fixed.lean) includes pointwise fixation of a whole set of letters.

## Short witnesses and the first failed test

Suppose a conjugate of $y$ by some element of the subgroup generated by $W$ fails to commute with $x$. Assume $D(x),D(y)\le n^{1.092}$ and $D(w)\le n^{1.055}$ for all $w\in W$. Stabilization at the first radius shows that a conjugating word of length at most $h$ suffices, by taking the centralizer of $x$ as the subgroup in the first movement argument.

Split a shortest word of length $d$ at each of its first $d$ positions. Conjugating $x$ by the inverse prefix and $y$ by the suffix gives a noncommuting pair at each position. A left member commutes with all later right members, by minimality. The triangular estimate in [OrbitEnergy](Ten/OrbitEnergy.lean), adapted from the short-conjugate argument of Adam Thomas, bounds the sum of the $d$ diagonal commutator supports by $8nL$. Every commutator lies within displacement $n^{1.11}$, so its support has size at least $n/2$ for all large $n$. This gives $d\le16L$. See [Relative](Structure/Relative.lean) and [Budget](Structure/Budget.lean).

Suppose now that each nonidentity difference $u^{-1}v$ of letters of $W$ fails to commute with some conjugate of $a$. Choose such conjugates successively, requiring each new difference to commute with all those chosen earlier. The same triangular estimate stops this process within $16L$ steps. Conjugation on this list distinguishes the letters of $W$. Hence at least one entry has at least $|W|^{1/\lfloor16L\rfloor}$ images. Each is a conjugate of $a$ by a word of length at most $1+\lfloor16L\rfloor$.

Read off the images of $q$ new pins. Quotients by one representative per answer fix all the pins and preserve distinctness of the conjugates within that class. If $|W|\ge\exp(L^{3.998})$ and $q\le L^{1.9964}$, the new alphabet containing all such quotients gives more than $\exp(L^{2.9965})$ distinct conjugates. The proof is in [Detector](Structure/Detector.lean), [Pins](Structure/Pins.lean) and [Abundance](Structure/Abundance.lean).

For the initial count we use the stronger exponent $3.999$ from the growth theorem. Before pinning, take words of length at most $\exp(L^{0.9999}/4)$. Their log cardinality is bounded below by a positive constant times $L^{3.9986001}$. Taking differences in one class of at most $L^{2.996}$ pins loses at most $L^{3.996}$ in the logarithm. The resulting words have length at most $\exp(L^{0.9999}/2)$. See [Rich](Structure/Rich.lean).

Finally suppose the new alphabet fails the test for two elements $a,b$, both detected by the preceding alphabet. Their normal closures under the new group commute. A collision at a single letter between distinct conjugates of $b$ is a collision on its entire orbit under the normal closure of $a$. This puts every orbit below $n^{0.533}$. In the other direction, Cauchy–Schwarz gives a lower bound on the expected number of agreements of two uniform conjugates of $a$, namely the sum over letters of the reciprocals of the orbit sizes. The upper bound on agreements then shows that at most $n^{0.998}$ letters lie on orbits smaller than $n^{0.4645}$. The two conclusions also hold with $a,b$ interchanged. See [Orbits](Structure/Orbits.lean), [Mean](Structure/Mean.lean) and [Pair](Structure/Pair.lean).

The last assertion is conditional on the existence of a failed test with these hypotheses. Proving that one must occur and eliminating the resulting pair of commuting normal closures are the remaining tasks at this stage.

## A tree of commutators

We want a short nonidentity word fixing at least $b$ blocks pointwise. At a node in the argument we have an alphabet $W$ defining the geometry of the blocks, and a subgroup $H\le\langle W\rangle$ from which the words have to be drawn. Both decrease as pins are added, but $H$ need not equal $\langle W\rangle$. In particular a pinned block may be preserved only as a set.

Assume the following conditions.

* A word of budget $U$ can fix any prescribed list of at most $M$ blocks pointwise.
* Fixing the ball of radius $h$ around a block forces fixation of the entire component. This follows from the normal-generation lemma.
* A region larger than $M$ admits a refinement. Every new ball in the region of radius at most $(D+1)^2 h$ has size at most $M$ or shrinks by a factor at least $r$. We assume $r^D$ exceeds the total number of blocks.
* We can perform $2D$ refinements down each branch. The costs of the conjugations and of the final word lie in the ranges of the preceding lemmas.

The precise finite hypotheses are in [Apply](Merge/Apply.lean) and [Find](Merge/Find.lean).

Suppose for now that all commutation tests succeed. To combine two words fixing two unions of whole components, conjugate one in the allowed subgroup so that they do not commute, and take the commutator. This fixes both unions because every element of the subgroup preserves them. With conjugation by a word of displacement at most $R$, measure the cost of a word $a$ by $D(a)+2R$, where here $D(a)$ denotes displacement. A binary merge multiplies the larger cost by at most four. See [Merge](Merge/Merge.lean).

Suppose first that a block has at most $b$ blocks in its ball of radius $(D+1)h$. Keep this outer ball and use the radius-$h$ ball as the target. Refine, choose one centre in the target from each new component meeting it, and decrease the outer radius by $h$. The new outer balls lie inside the old one, are disjoint, and shrink until they reach the leaf threshold. Recursively obtain a word for each new component. Combine the outputs, then use the radius-$h$ rule at the parent. See [Local](Merge/Local.lean).

If no such small ball is available in a component of size at least $b$, begin with an outer radius $(D+1)^2h$. Refine and look at the components meeting the inner ball of radius $(D+1)h$. If they are all small, take enough to cover between $b$ and $2b$ blocks in total. Otherwise repeat at a new centre in a large component meeting the inner ball, decreasing the outer radius by $(D+1)h$. At most $D$ steps suffice before using the first recursion. This is [Global](Merge/Global.lean).

To see why the merges stay cheap, give a child at binary height $k$ a weight of $2^k$. A capacity of $2^K$ suffices to merge any nonempty collection of total weight at most $2^K$. Choose two smallest children, raise the smaller one to the height of the second, and merge. The rounding is affordable by divisibility, since every remaining weight and the capacity are multiples of the second weight. For child regions of sizes $s_i$ the rounding $2^{\lceil\log_2 s_i\rceil}\le 2s_i$ now costs at most one extra binary level at each refinement. See [Balance](Merge/Balance.lean) and [Weight](Merge/Weight.lean).

Overall, height $\lceil\log_2(2b)\rceil+D+1$ suffices. When the blocks are disjoint and $b$ of them account for at least $n^{0.533}$ letters, this contradicts the fixed point bound if the final budget is at most $n^{1.092}$. Thus some test failed. [History](Merge/History.lean) selects the first failure by a strictly decreasing rank on preceding batches. [Find](Merge/Find.lean) gives the resulting commuting pair and the large class estimate for every eligible nonidentity element.

## Reading permutations in both directions

Here is a useful way of forcing a large order from a large set of induced permutations. Let $X$ be any set of permutations on $N$ points. Letters are elements of $X$ or their inverses. Fix a linear ordering of the points.

Reveal the images of a permutation in decreasing order. Given the earlier answers, choose a representative $x\in X$ with those answers. The answer given by $y$ at $i$ can be encoded by $x^{-1}y(i)$. The quotient fixes all points larger than $i$. Let $L_i$ be the set of all possible values at $i$ of such quotients, and define $R_i$ by reversing the inequalities. The answers can be recovered in order, so

$$
 |X|\le\prod_i |L_i|,\qquad |X|\le\prod_i |R_i|.
$$

This is [Reading](OrderJoin/Reading.lean). For $a\in L_i\setminus\{i\}$ and $b\in R_i\setminus\{i\}$ take quotients $u,v$ giving these values. Their supports meet just at $i$. Direct evaluation gives $uvu^{-1}v^{-1}=(i\,a\,b)$, a word of length at most eight. See [Spin](OrderJoin/Spin.lean).

Let $A_i$ consist of $i$ and the points lying with $i$ on a three-cycle of length at most eight. If both lists have nonidentity choices, both are contained in $A_i$. Otherwise the product of their sizes is at most $N$. Thus

$$
 |X|^2\le\prod_i\max(N,|A_i|^2).
$$

If $|X|\ge N^{0.9N}$ and $N>1$, at least $0.7N$ points have $|A_i|>N^{2/3}$. Indeed, if there are $p$ of them, then $1.8N\le 2p+4(N-p)/3$. See [Density](OrderJoin/Density.lean).

Mark a triple if its three-cycle is a conjugate of one of length at most eight by any word. Every marked triple costs at most $2N^3+8$. Shorten the conjugating word while preserving its effect on the three prescribed points. There are at most $N^3$ states, and removing a loop does not change the endpoint. The proof in [Shorten](OrderJoin/Shorten.lean) uses stabilization of reachable sets. [Images](OrderJoin/Images.lean) applies it to conjugation.

Marking is closed under permuting the three entries and under conjugating by marked cycles. Two points are related if they coincide or occur together in a marked triple. This is an equivalence relation, and all triples of distinct points in a class are marked. The key calculation is that $(i\,a\,b)$ and $(i\,p\,q)$ give $(i\,a\,p)$ for $a\ne p$. For five distinct letters, conjugate the first by the second and then by the inverse of the first to get $(p\,i\,a)$. The cases with fewer letters are in [Components](OrderJoin/Components.lean).

Take $t\ge 7$ with $20t(t+2)<7N$ and $(2(t+2))^3\le N^2$. Pack cycles of lengths $2,\ldots,t$, reserving two extra points for each cycle. This uses at most $t(t+2)$ points. At each step some class of size greater than $N^{2/3}$ is less than half occupied, and that class has enough spare room. See [Room](OrderJoin/Room.lean).

Pair every transposition of the next cycle with the swap of its two reserves. The pair is a product of two marked three-cycles. The resulting action on the reserves is disjoint from the desired cycle and cannot decrease its order. The total cost is at most $2t^2(2N^3+8)$. See [Cycles](OrderJoin/Cycles.lean) and [Packing](OrderJoin/Packing.lean). The order is divisible by the least common multiple of the integers from $1$ to $t$, which is at least $2^t$ by Mathlib's bound in Chebyshev's theory. Each letter may be lifted separately, even for an action with a kernel. The order in the image divides the original order. See [Large](OrderJoin/Large.lean).

## Joining actions on a growing union

Let $G$ act on at most $n$ letters, and write $d$ for a nonnegative cost on $G$ satisfying the triangle inequality, symmetry and $d(1)=0$. The application will use displacement. The proof works on $G$ so that each word is charged to its actual lift. We assume that at every step we can choose a new $k$-set $Z$ disjoint from the union $P$ already built, realising every permutation of $Z$ at cost $R$ while fixing $P$ pointwise. The old representatives can move the new points. We need to keep most of their distinct actions.

Partition $Z$ into $r$ stages of $w$ batches of size $b$, with $k=rwb$. Write $F_i$ for the first $i$ batches and $B_i$ for the next one, numbered from zero. Use $J_i(x)$ for the elements of cost at most $x$ preserving $P$ setwise and fixing $F_i$ pointwise, and $H_i(x)$ for those which also fix $P$ pointwise. Write $h(U,T)$ for the logarithm of the number of distinct restrictions to $T$ of members of $U$. See [Records](Actions/Records.lean) and [Zones](Actions/Zones.lean).

Two simple inequalities will be used throughout. To upper bound a count on $T\cup Y$, charge the record on $T$ and then, in each fibre, translate by one representative inverse to count the possible records on $Y$. For a lower bound take independent representatives on $T$ and $Y$, the latter fixing $T$ pointwise. In the product with the latter on the right we recover the first from its action on $T$, then remove it and read the second. See [Product](Actions/Product.lean).

For $x\ge R$ put $u_0(x)=b\log n$ and $u_{i+1}(x)=h(H_i(10x),B_i)$. Then

$$
 h(J_i(4x),B_i)\le u_i(x).
$$

For $i>0$ use an element $s$ swapping the previous batch with the current one, fixing all earlier batches and $P$. For $v\in J_i(4x)$ the commutator $s^{-1}vsv^{-1}$ belongs to $H_{i-1}(10x)$. Its record on the previous batch determines that of $v$ on the current one. See [Shift](Actions/Shift.lean) and [Grid](Actions/Grid.lean).

Consider the stage between indices $a$ and $a+w$, and let $T$ be its union. Write $V(x)=h(H_a(x),T)$ and $C_i(x)=h(J_i(x),P)$. The upper bound applied one batch at a time and the lower bound using a product of $w$ representatives give

$$
 h(J_a(2x),T)\le\sum_{i=a}^{a+w-1}u_i(x),\qquad
 \sum_{i=a}^{a+w-1}u_{i+1}(x)\le V(10wx).
$$

The first inequality keeps the ambient cost $2x$ until taking a difference in the fibre, which costs $4x$. For the second each representative fixes all the earlier batches. See [Compare](Actions/Compare.lean). Count restrictions to $P\cup T$ with cost $2x$ in the two possible orders. With $F=10w$, this gives

$$
 C_a(x)+V(x)+u_{a+w}(x)
 \le C_{a+w}(Fx)+V(Fx)+u_a(x).
$$

See [Stage](Actions/Stage.lean). Sum over $x=F^iR$ for $0\le i<D$. Replacing $x$ by $Fx$ in any of the sums costs at most its final endpoint value. If the final number of points is $N=mk$, the endpoint charges for $C$ and $V$ are at most $N\log N$ and $wb\log n$. Since every stage uses the same radii, adjacent $u$ terms cancel exactly. Only the initial $Db\log n$ remains. See [Scales](Actions/Scales.lean) and [Loss](Actions/Loss.lean).

Now multiply by the fresh actions on $Z$. The old representatives fix $Z$ pointwise, so both records survive. This contributes $D\log(k!)$ to the sum at the price of one more $N\log N$ endpoint charge. Over $m$ blocks the logarithmic count at radius $F^D R$ is therefore at least

$$
 m\left(\log(k!)-b\log n-
       \frac{(r+1)N\log N+k\log n}{D}\right).
$$

[Gain](Actions/Gain.lean) and [Combine](Actions/Combine.lean) prove this using any supplied lower bound $A\le\log(k!)$. When the result exceeds $0.9N\log N$ the preceding large-order lemma applies. The homomorphism is the restriction of the stabilizer of the final union, with the original cost pulled back to that subgroup. See [Restrict](Actions/Restrict.lean) and [Full](Actions/Full.lean).

## Paying for the scales

Write $L=\log n$ and $u=\log L$. Set

$$
 r=\lceil L^{0.993}\rceil,\quad w=\lceil L^{0.007}\rceil,\quad
 b=\lceil L^{0.994}\rceil,\quad k=rwb,\quad
 m=\lceil 10000 L^2/k\rceil,\quad N=mk.
$$

Use $D=\lceil 6L/u\rceil$, $t=\lceil 3L\rceil$ and $R=n^{0.05}$. All ensuing inequalities hold for sufficiently large $n$. The uniform size assumptions on $L$ are spelled out in [Numbers](Parameters/Numbers.lean).

We have $10000L^2\le N\le 10008L^2$, $\log N\le 2.001u$, $bL\le k$ and $500m(r+1)\le D$. In the last inequality the small saving comes from $m(r+1)=O(L^{0.999})$, whereas $D$ has order $L/u$. See [Counts](Parameters/Counts.lean). The elementary bound $\log(k!)\ge k\log k-k$ gives $\log(k!)\ge1.98ku$ by [Factorial](Parameters/Factorial.lean).

The lower bound from the joining calculation exceeds $0.9N\log N$. To see the slack, divide by $Nu$. The initial contribution is at least $1.98$. The three charges are at most $1/u$, $2.001/500$ and $1/6$. This leaves more than $0.9\cdot 2.001$. See [Balance](Parameters/Balance.lean).

The choice of $t$ satisfies the size requirements of the order lemma and $2^t>n$ by [Space](Parameters/Space.lean). Finally $\log(10w)\le0.008u$ and $Du\le6.1L$. Thus $(10w)^D R\le n^{0.0988}$. The polynomial cost of the order lemma is at most $10^{16}L^8$, which fits inside the remaining allowance. See [Depth](InsideGrowth/Depth.lean) and [Join](InsideGrowth/Join.lean).

Consequently a group in which every element of cost at most $n^{0.100}$ has order at most $n$ has a set of fewer than $N$ pins obstructing every new full $k$-point action of cost at most $n^{0.05}$. This is **obstruction** in [Complete](Parameters/Complete.lean).

## Obtaining the refinement rule

Work with a group acting on at most $n$ points. Assume each element of cost at most $n^{0.100}$ has order at most $n$. Use the set $P$ of fewer than $N$ pins obtained above.

On a set $A$ outside $P$ of size at most $L^3$, join two distinct points $x,y$ if an element of cost at most $n^{0.043}$ sends $x$ to $y$ while fixing $P$ and all other points of $A$. Taking the inverse gives the opposite move. Each move fills a vacancy and leaves a vacancy at a new position.

We claim the number of ordered edges is at most $2(k+2)|A|$. Otherwise remove vertices of degree at most $k+2$ until every remaining vertex has larger degree. Take a longest simple path. Every neighbour of its first vertex lies on the path. Truncate at the last such neighbour to get a path $x_0,\ldots,x_j$ with $j\ge k+2$, and a second return edge to $x_0$ at some $x_i$, with $2\le i<j$. See [Paths](Vacancy/Paths.lean) and [Degrees](Vacancy/Degrees.lean).

Take $x_0$ as the vacancy. On the occupied positions $x_1,\ldots,x_j$, closing each of the two walks realises
$$
 a=(1,\ldots,i),\qquad c=(1,\ldots,j).
$$
Every lift costs at most $|A|n^{0.043}$. The cycles $a$ and $a^{-1}c$ have supports meeting precisely at $i$. The commutator gives the triple $(i,1,i+1)$, linking two consecutive positions. Translating by $c$ connects the whole path. See [Route](Vacancy/Route.lean), [Circuit](Vacancy/Circuit.lean) and [Seats](Vacancy/Seats.lean).

Reserve two occupied positions and realise any permutation on $k$ others by correcting each transposition with the swap of the two reserves. The estimate for marked triples from the joining argument bounds the cost by $20|A|^5 n^{0.043}\le n^{0.05}$. This contradicts the choice of $P$. See [Fill](Vacancy/Fill.lean), [Lift](Vacancy/Lift.lean) and [Sparse](Vacancy/Sparse.lean).

Now fix any region $Y$ and let $M=\lceil L^{1.9954}\rceil$. There is a set $T$ of at most $M$ additional pins in $Y\setminus P$ such that the number of distinct ordered pairs of remaining points in $Y$ joined by a move fixing $P\cup T$ of cost at most $n^{0.043}$ is at most
$$
 \frac{2(k+2)}{M+1}|Y|^2 .
$$
To prove this when there are enough points, count the choices of $T,x,y$ with $|T|=M$. Such a choice gives the vacancy edge $x,y$ on $T\cup\{x,y\}$. Conversely the edge and its ambient set determine $T$. Apply the bound for the number of edges and divide by the number of choices of $T$. See [Sample](Vacancy/Sample.lean) and [Descent](Vacancy/Descent.lean).

Take any fixed shrinkage factor $s$. We have $4s^2(k+2)\le M+1$ for sufficiently large $n$. If any two points of $B\subseteq Y$ can be joined by such a move, then either $|B|\le 1$ or $s|B|\le |Y|$. Indeed in the second case we count $|B|(|B|-1)\ge |B|^2/2$ pairs. This remains true if more constraints are imposed. See [Refine](Vacancy/Refine.lean) and [Whole](Vacancy/Whole.lean).

For the vector provided by the diameter obstruction, apply this statement to each subgroup, pulling back the original displacement. The element order in the subgroup is its original order. Thus one vector works for every subgroup and action, even if chosen after earlier refinements. See [Consequence](Vacancy/Consequence.lean).

## From vacancy refinement to the first failed test

Start with an alphabet consisting of the full displacement ball of radius $v$. A batch of pins replaces the alphabet by words of length at most $c=2(1+\lfloor16L\rfloor)$ in that alphabet fixing the new pins. Write $X$ for the union of the batches and $U$ for the resulting alphabet. If at most $j$ batches are used and $c^jv\le t$, then
$$
  \{g:d(g)\le v,\ g|_X=1\}\ \subseteq U\ \subseteq
  \{g:d(g)\le t,\ g|_X=1\}.
$$
The first inclusion holds because one-letter words survive. The second follows by induction. See [Alphabet](Batch/Alphabet.lean) and [Ledger](Batch/Ledger.lean).

Suppose a subgroup $K$ acts on disjoint nonempty blocks of letters, each with a pointwise base of at most $e$ letters. That is, for each block there are at most $e$ letters whose pointwise stabiliser in $K$ fixes the block pointwise. Suppose we start with a set of pins forcing every move of cost at most $t$ to belong to $K$. The initial vacancy pins on the blocks cost one letter per block, chosen inside it. The same conversion works for every subsequent refinement. See [Chart](Batch/Chart.lean) and [Split](Batch/Split.lean).

Use $U$ for the commutation tests and the full pinned ball of radius $t$ for the geometry. Every refinement adds at most $M$ pins. Use the newest batch if it has room, and otherwise start another. Each batch closed in this way has more than $q-M$ pins, counted with repetitions between batches. Thus the numerical budget in [Plan](Batch/Plan.lean) suffices. See [Book](Batch/Book.lean). The geometric depth is at most $2D$. To supply a seed at a leaf, we have at most $jq+2Me$ point constraints, including the bases used to freeze up to $2M$ blocks. The growth estimate supplies a nonidentity element in the smaller ball fixing all of them. See [Leaf](Batch/Leaf.lean) and [Realise](Batch/Realise.lean).

There is one subtlety at the first failure. It may occur at a predecessor before even the initial pins have all been imposed. We keep the two inclusions above for the actual pins at that failure. The number of pins there is at most the initial number plus $10008L^2+2DM$. This follows by taking a family of all histories satisfying the cardinality bound, closed under removing the last batch. See [Trim](Batch/Trim.lean). Thus the remaining subgroup contains a full displacement ball with these actual pins at the smaller radius. One can restart the argument there if a suitable new action is available. See [Failure](Batch/Failure.lean). The first run, [Singleton](Batch/Singleton.lean), takes the blocks to be the individual letters.

## Running the first test

Write $L=\log n$ and choose the fixed shrinkage factor $\lceil\exp(5000)\rceil$. The depth $D=\lceil L/5000\rceil+1$ then satisfies $4^D\le n^{0.003}$ for large $n$. For $b=\lceil n^\beta\rceil$ and a starting merger budget of $n^{0.002}$ the cost after $\lceil\log_2(2b)\rceil+D+1$ levels is at most
$$
 256 n^{2\beta+0.005}.
$$
See [Depth](Budgets/Depth.lean). In [Sizes](Budgets/Sizes.lean) the initial number of batches allowed is $a=\lceil L^{0.9992}\rceil$, the total is $j=2a$, each has capacity $q=\lfloor L^{1.9964}\rfloor$, and the local bases may have up to $e=\lceil4L\rceil$ points. Our initial pin budget is $C L^{2.9954}$ for any fixed $C$. Then
$$
 C L^{2.9954}+10008L^2\le aq,\qquad aq+2DM<j(q-M),\qquad jq+2Me\le L^{2.996}.
$$
Each run adds at most $10012L^{2.9954}$ pins.

For any fixed $0<\delta\le0.0005$, use the full inner ball with radius $n^{\delta/2}$ and outer ball with radius $n^\delta$. Since $j\log(34L)=o(L)$ the batch enlargements fit. The geometric cost $2(D+1)^2\lceil2 n^{0.037}\rceil n^\delta$ is at most $n^{0.043}$. See [Radius](Budgets/Radius.lean). At the first failure the two elements have displacements bounded coordinatewise by either $(n^\sigma,n^\sigma)$ or $(n^{0.042},n^\tau)$ where we may specify
$$
  0.042\le\sigma\le\tau\le1.092,\qquad 2\beta+0.005<\sigma.
$$
The conditions on the actions appear in [Run](Budgets/Run.lean).

In particular, assume the two growth inputs and suppose the diameter is greater than $n^{4.798}$. Take $\delta=0.0005,\ \beta=0.533,\ \sigma=\tau=1.072$. Then [BatchCost.initial](Budgets/First.lean) gives one vector with all previous tests and a symmetric set $U$, with $K=\langle U\rangle$, such that
* $U$ lies between the two pinned balls for at most $10012L^{2.9954}$ actual pins.
* There exist nonidentity elements $x,y$ of $K$ of displacement at most $n^{1.072}$ with commuting normal closures $A,B$ in $K$.
* Both $A$ and $B$ have orbits of size less than $n^{0.533}$ everywhere, and of size at least $n^{0.4645}$ except on at most $n^{0.998}$ letters each.
* Every nonidentity $g\in K$ of displacement at most $n^{1.072}$ has more than $\exp(L^{2.9965})$ distinct conjugates by members of $U$.

The same vector works for the second choice $\tau=1.092$ with the additional asymmetric alternative. This theorem supplies necessary conditions for a counterexample. We now show how to exclude them.

## An elementary argument about the whole of a permutation group

The next lemmas concern a finite group acting on $N$ letters. Suppose every nonidentity element fixes at most $F$ letters and $F(F+1)<N$. Here the restriction is on the entire group. Applying these results to a ball requires a separate argument showing that the ball covers a group.

Two commuting subgroups cannot both have order greater than $N$. Otherwise, on each orbit of the first, a nonidentity member of the second fixes the whole orbit, since it can be chosen to fix a given point. Thus the orbit sizes are at most $F$. The expected number of fixed points of a uniform element of the first subgroup is at least $N/F$ and at most $F+1$, a contradiction. The Lean proof also works for $F=0$. See [Action](Maximal/Action.lean) and [Count](Maximal/Count.lean).

This controls all subgroups of nilpotency class at most two. Their derived subgroups are abelian and have size at most $N$. For any subgroup of size at most $N$ some two letters have trivial common stabilizer in that subgroup. Indeed, averaging over the first letter leaves at most $F+1$ elements, and averaging over the second leaves fewer than two. Apply this to the derived subgroup. In the class-two subgroup the stabilizer of these two letters is now abelian. Hence the class-two subgroup has size at most $N^3$.

Every abelian section has size at most $N^3$ as well. For this we use the elementary abelianization argument in [Sabatini, Lemma 2](https://arxiv.org/html/2107.13506v2), with the pairing proof in [González-Sánchez and Klopsch, Theorem 3.3](https://arxiv.org/html/1003.6048v1). The proof is included in Lean. Choose a subgroup $G$ of least order among those maximizing $|G/G'|$. Every maximal subgroup contains $G'$ and so is normal, proving nilpotence. In a smallest counterexample to $G'\le Z(G)$, quotienting by a central subgroup inside $[G,G']$ shows that $[G,G']$ is itself central and has no nontrivial proper subgroup. Counting zeros of the commutator pairing on $G\times G'$ by rows and columns gives
$$
  |G:C_G(G')|=|G':G'\cap Z(G)|.
$$
But $C_G(G')'\le G'\cap Z(G)$ by the three subgroups lemma, contradicting maximality. See [Peak](Maximal/Peak.lean), [Reduction](Maximal/Reduction.lean), [Tally](Maximal/Tally.lean), [Rows](Maximal/Rows.lean), [Section](Maximal/Section.lean) and [Ambient](Maximal/Ambient.lean).

Put $b=N^3$ and take $k$ with $b^2<2^{k+1}$. In any subgroup $H$ of order greater than $(b^2)^{2k+1}$ the intersection of any two normal subgroups of orders greater than $b$ also has order greater than $b$. Here is the argument.

* If $|R|>b$ and $|J|>(b^2)^{k+1}$, then $|[J,R]|>b^2$. Otherwise $J_0=C_J([J,R])$ has index at most $(b^2)^k$ by counting images of at most $k$ generators. The three subgroups lemma gives $[J_0',R]=1$. But $|J_0'|\ge |J_0|/b>b$, a contradiction.
* Suppose $R,S$ are normal in $H$, both of size greater than $b$, and $P=R\cap S$ has size at most $b$. Put $J=C_H(P)$. Then $|J|>(b^2)^{k+1}$. Both $[J,R]$ and $[J,S]$ have size greater than $b^2$. Their commutator lies in $P$, and $[J,R]$ centralizes $P$. Hence $[J,R]'$ centralizes $[J,S]$, again impossible.

See [Generators](Maximal/Generators.lean), [Commute](Maximal/Commute.lean) and [Intersection](Maximal/Intersection.lean).

## From small kernels to a bound on the whole group

Here is the rest of the elementary proof. Put $b=N^3$ and take any natural number $s$ with $N<2^s$. Then
$$
 |G|\le N^{82s+6}.
$$
For this argument put $k=6s$ in the intersection lemma and let $T=(b^2)^{2k+1}$.

For any subgroup $H$ of order greater than $T$ acting on an invariant set with kernel of size at most $b$, some $H$-orbit there has kernel of size at most $b$. In fact the intersection of the orbit kernels is small, so apply the intersection lemma. See [Pieces](SmallAction/Pieces.lean).

Keep subgroups $H\triangleleft J$ with $J/H$ abelian, and one $H$-orbit $Y$ preserved by $J$ where the kernel of $H$ has size at most $b$. Start with $H=J=G$. Write $q=|J:H|$. We will at least double $q/|Y|^2$ at every step, at cost at most $N^2$ in $|H|$.

Choose $x\in Y$. Passing to $H_x,J_x$ preserves $q$ by orbit-stabilizer. If all $H_x$-orbits in $Y$ have size at most $|Y|/2$, take this step. Otherwise choose $y$ in the unique larger orbit. The paired suborbit has the same size, so equals it, and some element of $H$ swaps $x$ and $y$. Further, $J_x$ preserves the large orbit by normality. Passing to $H_{x,y},J_{x,y}$ still preserves $q$. Now enlarge $J_{x,y}$ to the setwise stabilizer of the pair in $J$, doubling $q$. The resulting quotient is abelian since it embeds in $J/H\times C_2$. See [Large](SmallAction/Large.lean), [Pair](SmallAction/Pair.lean) and [Station](SmallAction/Station.lean).

Call the resulting subgroups $V\triangleleft U$. If $|V|>T$, take a $V$-orbit $Y'$ in $Y$ with kernel of size at most $b$. Restrict $U$ to the setwise stabilizer of $Y'$, losing at most $|Y|/|Y'|$ in the quotient. Thus either the factor of two from halving the orbit or that from doubling the quotient survives in the ratio with the squared orbit size. See [Keep](SmallAction/Keep.lean) and [Double](SmallAction/Double.lean).

The ratio starts at least $1/N^2$ and never exceeds $b$. Since $2^{5s}>bN^2$ we cannot perform $5s$ such steps. Thus $|G|\le N^{10s}T=N^{82s+6}$. See [Size](SmallAction/Size.lean) and [Fixity](SmallAction/Fixity.lean). In applications the conclusion contradicts a group of order greater than $\exp((\log n)^{2.9965})$ if $N\le n$ and $n$ is large. Extending the fixity condition from a short ball to an entire subgroup requires separate work.

## The short-series argument inside a subgroup

The argument below applies to a finite group $H$ with any finite marking $T$ generating it. All lengths in this section refer to $T$. Let $n$ be sufficiently large, $L=\log n$ and
$$
 R=\exp(L^{0.9999}/4), \qquad r=R^{1/10}.
$$
Assume every word of length at most $n^{0.20}$ has order at most $2n^{0.533}$.

We use the short-series part of the same [growth certificate](https://github.com/seaneberhard/finitary-gromov-lean/blob/611c4f294055034aa5809372280baa459969198e/powergap/PowerGap/Certificate.lean) at exponent $3.999$. It is essential here that this part allows arbitrary groups. It gives a series from $1$ to $H$ if $\log|T^R|\le c(\log R)^{3.999}$. Every layer either has a full transversal in $T^r$ or has a cyclic generator lifted in $T^r$. See [Layer](InsideGrowth/Layer.lean). We use neither normality nor any restriction on the number of trivial layers.

Every strict step supplies a short element of the larger subgroup outside the smaller one. From $j$ such steps we have at least $2^j$ distinct products of length at most $jr$. Indeed adding each step gives the old set and a disjoint translate by the new element. Every layer can be crossed at cost at most $2n^{0.533}r$, using the order hypothesis to bound the exponents in the cyclic case. See [Binary](InsideGrowth/Binary.lean) and [Cost](InsideGrowth/Cost.lean).

Take $k=\lceil 5L^4\rceil$. Then $kr\le R$ and $2n^{0.533}kr\le n^{0.534}$. For every integer $q\le L^{2.996}$ we have
$$
 qL+L^{3.998}\le c(\log R)^{3.999},\qquad qL+L^{3.998}< k\log 2.
$$
Consequently if $\log|T^R|<qL+L^{3.998}$ for any such $q$, the series exists, has fewer than $k$ strict steps, and the entire group lies in the ball of radius $n^{0.534}$. See [Scale](InsideGrowth/Scale.lean) and [Alternative](InsideGrowth/Alternative.lean).

Suppose now $|H|>\exp(L^{2.9965})$ and $H$ acts on $N\le n$ points. If all nonidentity elements of length at most $n^{0.534}$ have at most $F$ fixed points and $F(F+1)<N$, the small-diameter case contradicts the elementary bound of the last section. We conclude $\log|T^R|\ge qL+L^{3.998}$ for every allowed $q$. See [Force](InsideGrowth/Force.lean).

We will also use the same refinement procedure inside a subgroup. For this application we can also use the weaker estimate obtained at depth $\lceil 10L/\log L\rceil$.
$$
 0.9\cdot 2.001+0.002\cdot 2.001+0.001+0.1<1.98 .
$$
The product of the change-of-radius factors now costs at most $n^{0.088}$, and with the $n^{0.05}$ starting radius and polynomial in $L$ for the order test the total fits $n^{0.14}$. Thus it suffices to know the order bound up to $n^{0.14}$ for the same refinement statement at $n^{0.043}$. See [Depth](InsideGrowth/Depth.lean), [Join](InsideGrowth/Join.lean) and [Refine](InsideGrowth/Refine.lean).

## Repeated actions at a first failure

Write $H,K$ for the two commuting normal closures in a failure. This part is directional. Assume only that the element generating $H$ as a normal subgroup has cost at most $n^{p-0.001}$, for $0.043\le p\le1.093$. Its conjugates by words in at most $\lceil 2n^{0.037}\rceil$ letters of $U$ generate $H$ and have cost at most $n^p$. Also $|H|>\exp(L^{2.9965})$. See [Normal](Copies/Normal.lean).

Let $m=\lceil n^\delta\rceil$ and $q=\lceil n^{\beta-\delta}\rceil$ with $0\le\delta\le\beta$ and $2\beta-\delta<0.999$. Call a joint orbit heavy if it contains at least $m$ orbits of $H$. Suppose the heavy part $Y$ has more than $n^{0.999}$ letters. We use the following two tests at the same vector.

* Every nonidentity element of displacement at most $n^{p+0.534}$ fixes fewer than $n^\beta$ letters.
* Every element whose square is nonidentity and whose displacement is at most $n^{p+0.733}$ fixes fewer than $n^\beta$ letters.

In a heavy joint orbit with $l$ orbits of $H$, keep $\lfloor l/m\rfloor$ of those whole orbits. This gives one $H$-invariant set $X$ with
$$
 |Y|\le 2m|X|,\qquad m|X\cap T|\le |Y\cap T|
$$
simultaneously for every $K$-invariant set $T$. Indeed the $H$-orbits in the joint orbit are translates of one another by $K$, so they meet $T$ equally. This avoids subdividing the multiplicities into ranges. The same count gives the identity $|Kx|=l|Hx\cap Kx|$. See [Orbits](Copies/Orbits.lean), [Table](Copies/Table.lean), [Block](Copies/Block.lean) and [Select](Copies/Select.lean).

By [Sizes](Copies/Sizes.lean), $q(q+1)<|X|$. The fixed set of any member of $H$ is $K$-invariant, so each of the two tests gives fewer than $q$ fixed letters in $X$ under the respective hypotheses. For $g\in H$ of cost at most $n^{p+0.20}$ take a period $j$ occurring most frequently on $X$, counting letters. The size of its class is at least $\sqrt{|X|}$, since each period is at most the size of its class. Also $j<n^{0.533}$ by the bound on all $H$-orbits. Thus $g^j$ fixes more than $q$ selected letters, so $g^{2j}=1$ by the second test. See [Action](Copies/Action.lean), [Power](Copies/Power.lean) and [Mark](Copies/Mark.lean).

Use the previous section for this marking of $H$ and its action on $X$. The two inputs are precisely the order estimate just obtained and the first test. Hence for every $P$ of at most $L^{2.996}$ pins, even outside $X$, there are at least $\exp(L^{3.998})$ members of $H$ fixing $P$ and having displacement at most $n^{p+0.0005}$. Indeed recording the images of $P$ loses at most $n^{|P|}$, and taking differences costs at most a factor of two. See [Supply](Copies/Supply.lean) and [Fibre](Copies/Fibre.lean).

[Result](Copies/Result.lean) packages these conclusions for arbitrary such parameters and checks the first instance $p=1.073$, $\beta=0.570$, $\delta=0.304$ directly from the simultaneous tests. This is a consequence of excess multiplicity. A separate commutator argument is needed to rule it out.

## Ruling out the excess multiplicity

Keep the setting of the previous section. Suppose also that the displacement test for nonidentity elements has threshold $n^\beta$ up to $n^z$, with
$$
 p+2(\beta-\delta)+0.005<z\le 1.739.
$$
Then the heavy region has at most $n^{0.999}$ letters. See [Families.multiplicity](Families/Multiplicity.lean). The first instance uses $z=1.611$.

Here is how the proof exploits the common selection $X$. Two families $U,V\subset H$ each of size greater than $n$ and with short enough elements cannot commute across the two families. Otherwise two distinct members of $V$ agree at each specified point of $X$, hence on its whole $\langle U\rangle$-orbit. The agreement bound on $X$ implies that each of these orbits has fewer than $q$ letters. The set $T$ of letters on such small orbits is $K$-invariant. Thus
$$
 m|X|\le |T|\le q(n^\beta+1)\le m q(q+1),
$$
contrary to the size of $X$. The upper bound is the earlier count of coincidences in $U$ on the original letters. See [Exclude](Families/Exclude.lean).

This lets us merge two families of more than $H_0=\exp(L^{2.5})$ elements. The set of all commutators must have more than $n$ elements. Otherwise record the commutators of each member of the second family against at most $\lfloor16L\rfloor$ members of the first. The earlier triangular commutation bound allows us to choose these probes so that differences within each class centralize the first family. Since there are at most $n^{\lfloor16L\rfloor}$ records, one class has more than $n$ elements, which was just ruled out. Now take all conjugates of these commutators by the short alphabet $W_P$ obtained after pinning. The same argument, recording conjugates this time, gives more than $H_0$ values, since $nH_0^{\lfloor16L\rfloor}<\exp(L^{3.998})$. See [Probe](Families/Probe.lean), [Code](Families/Code.lean), [Products](Families/Products.lean) and [Numbers](Families/Numbers.lean).

We run the weighted tree on singleton blocks of $X$, retaining a family of this size at each node. The pointwise stabilizers of unions of components are normal in the relevant group. So the merged family fixes the union, and the cost with twice the move budget included goes up by at most a factor of four. See [Merge](Families/Merge.lean), [Scheme](Families/Scheme.lean) and [Tree](Families/Tree.lean). Divide displacement by $n^{p+0.06}$ to use the faster refinement rule on the action on $X$. Indeed the order bound holds up to displacement $n^{p+0.20}$ and refinement is needed up to $n^{p+0.103}$. The pin count stays within the allowance $L^{2.996}$. The target $q=\lceil n^{\beta-\delta}\rceil$ costs at most $256 n^{p+2(\beta-\delta)+0.005}$, with room for the factor 16 needed in the commutation test. See [Rescale](Families/Rescale.lean), [Disk](Families/Disk.lean) and [Budget](Families/Budget.lean).

At the root the family has a nonidentity member fixing $q$ selected letters. It therefore fixes at least $n^\beta$ letters, contrary to the test at $z$. The proof works in either direction given the indicated cost bound on the corresponding normal generator.

## Restarting on the common refinement

Let $H,K$ be the two commuting groups, normal in $J=\langle U\rangle$. Use the intersections $I_x=Hx\cap Kx$ as blocks. They form a partition permuted by $J$. Their stabilizers have small pointwise bases. Here is a direct proof that avoids passing to the permutation group induced on a block.

Pin $x$ first. Suppose that the pins so far force a subset $Y\subset I_x$ containing $x$ to be fixed pointwise. If the block is not already forced, take $a\in H$ with $ax\in I_x$ moved by an element $g$ of the pin stabilizer. The two sets $Y$ and $aY$ are disjoint. Indeed $gag^{-1}$ and $a$ lie in $H$ and commute with $K$. If $y,ay$ both belong to $Y$, then these two elements agree at $y$ and hence throughout $Kx$, contrary to the choice of $g$. Pinning $ax$ now forces all of $aY$ by the same argument with $x$ and $y$ interchanged. Thus each new pin doubles the size of the forced set, so $\lceil4\log n\rceil$ suffice. See [Cells](Intersections/Cells.lean), [Basis](Intersections/Basis.lean) and [Action](Intersections/Action.lean).

If $|Kx|\ge n^{0.4645}$ and the joint orbit has fewer than $\lceil n^\delta\rceil$ copies of the $H$-action, then $|I_x|\ge n^{0.4645-\delta}$. This only needs a multiplicity bound in **one** direction. Keep the blocks at least that large. They cover all but $2n^{0.999}$ letters and each has fewer than $n^{0.533}$ letters. The new target is $\lceil n^\theta\rceil$ blocks for $\theta=0.533-(0.4645-\delta)$. See [Size](Intersections/Size.lean), [Weight](Intersections/Weight.lean) and [Restart](Intersections/Restart.lean).

Here $s$ bounds the first element's displacement exponent in the old pair, $p=s+0.001$, and the columns $\beta,\delta,z$ refer to the multiplicity lemma. In the first row the power test uses the separate threshold at $1.807$. On subsequent rows the test at $z$ suffices for both hypotheses.

| $s$ | $\beta$ | $\delta$ | $z$ | block exponent | $\theta$ | next $s$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1.072 | .570 | .304 | 1.611 | .1605 | .3725 | .751 |
| .751 | .555 | .169 | 1.532 | .2955 | .2375 | .481 |
| .481 | .555 | .1112 | 1.532 | .3533 | .1797 | .3645 |
| .3645 | .541 | .084 | 1.285 | .3805 | .1525 | .311 |

Each next $s$ is strictly above $2\theta+0.005$. The pin count increases by at most $10012L^{2.9954}$ at each restart and the outer scale exponent halves. The vector does not change. The alphabets and the pairs may change. See [Test](Intersections/Test.lean) and [Rows](Intersections/Rows.lean).

The exact result is [Intersections.required](Intersections/Result.lean). In a counterexample to the large-degree bound $n^{4.798}$ there is an alphabet with at most $50060L^{2.9954}$ pins and outer radius $n^{0.00003125}$, for which each nonidentity element of its group of displacement at most $n^{1.092}$ has more than $\exp(L^{2.9965})$ conjugates by members of the alphabet. Its pair has displacement exponents at most either $(0.311,0.311)$ or $(0.042,1.092)$. In the first case the multiplicity estimate holds with $\delta=0.084$ in both directions. In the second case it holds with $\delta=0.068$ for the copies of the first action. We will exclude both alternatives.

## A shorter way to detect primes

Here are two elementary lemmas for the next part of the argument. They are independent of the preceding numerical restarts.

First let $D$ be a subgroup of a finite group, $C\le D$ cyclic of order $u$, and $v$ normalize $D$ with $v^p=1$ for a prime $p$ not dividing $\varphi(u)$. Put $C'=vCv^{-1}$ and $I=C\cap C'$. Both $I$ and $vIv^{-1}$ are subgroups of $C'$ of the same order. Since $C'$ is cyclic they are equal. As $|\operatorname{Aut}(I)|=\varphi(|I|)$ divides $\varphi(u)$, conjugation by $v$ is trivial on $I$. Counting products gives
$$
                       |C_D(v)|\ge |I|\ge u^2/|D|.
$$
This gives the whole lower bound directly. See [PrimeCounts.fixed_part](PrimeCounts/Cyclic.lean).

Second, let $g$ be a permutation for which each period accounts for fewer than $n^{0.50695}$ letters. Suppose on a set $X$ of at least $n/2$ letters we can write
$$
 q_x=d_xu_x,\qquad d_x\le n^{0.15},\quad u_x\le n^{0.533},
$$
where $q_x$ is the period at $x$. Attach a positive integer $M_y\le n^2$ to each $y\in X$. Suppose that for each prime dividing $u_x$ at most $n^{0.90}$ letters $y\in X$ fail to have that prime dividing $M_y$. This is impossible for sufficiently large $n$.

Indeed call $(x,y)$ compatible when every prime of $u_x$ divides $M_y$. The divisor estimate with exponent $0.01$ bounds the number of incompatible pairs by $|X|n^{0.91}$. On the other hand, for fixed $y$ write $u_x=b^2a$ with $a$ squarefree. For compatible pairs, $a\mid M_y$ and $b\le n^{0.27}$. There are at most $n^{0.15+0.27+0.01}$ possible periods, accounting for at most $n^{0.93695}$ letters. Adding both estimates gives $|X|\le n^{0.91}+n^{0.93695}$, a contradiction. In particular no estimate for the number of smooth integers or simultaneous choice of a common list of primes is needed. See [Factors](PrimeCounts/Factors.lean), [Count](PrimeCounts/Count.lean) and [Result](PrimeCounts/Result.lean).

[Sum](PrimeCounts/Sum.lean) records a useful sufficient condition for the prime hypothesis. Suppose the group $J$ has orbits of size at most $n^{0.5495}$ on $X$. For each prime of $u_x$ find an element of $J$ of order $p$ fixing at most $n^{0.541}$ letters, and prove it fixes at least $n^{0.32}$ letters on each orbit through a $y$ for which $p\nmid M_y$. Then at most $n^{0.5495+0.541-0.32}$ letters can fail the test.

## Where a large order would have to hide

Let $J=\langle U\rangle$, $H=\langle a^J\rangle$, $K=\langle b^J\rangle$ be the groups obtained above, with $a\in J$. In the following argument all we need about their sizes is the large typical $K$-orbit and the upper bound on the $H$-orbits. Assume some $g\in H$ of displacement at most $n^{0.55}$ has order greater than $n$. The repetition test says that each period of $g$ occurs on fewer than $n^{0.50695}$ letters.

Retain the letters $x$ with $|Kx|\ge n^{0.4645}$ and period $q_x\ge n^{0.49295}$. At most $n^{0.998}+n^{0.9999}$ letters are lost. Write $O_x=Jx$, $I_x=Hx\cap Kx$, and $r_x=|I_x|$. Since $g$ commutes with $K$, the $g$-cycle of $x$ visits $d_x$ orbits of $K$ for $u_x$ letters each. The whole union of these orbits has period $q_x$, so
$$
 q_x=d_xu_x,\quad d_x |Kx|<n^{0.50695},\quad d_x\le n^{0.04245},\quad u_x\ge n^{0.4505}.
$$
The image $D_x$ of the setwise stabilizer of $I_x$ in $H$ acts regularly on $I_x$. Transitivity follows from the definition of $I_x$, and two elements agreeing at $x$ agree on $Kx$. The same construction for $\langle g\rangle$ gives a cyclic subgroup of order $u_x$, so $u_x\mid r_x$. See [Regular](RegularCells/Regular.lean), [Return](RegularCells/Return.lean) and [Periods](RegularCells/Periods.lean).

The numbers $r_x$ and $|Kx|$ are constant throughout $O_x$. Thus each period there is a product of an integer at most $n^{0.04245}$ and a divisor of $r_x\le n^{0.533}$. Counting periods with the divisor bound $n^{0.0001}$ gives $|O_x|\le n^{0.5495}$. Use the marker $M_x=|O_x|\varphi(u_x)$. If $v\in J$ has prime order $p\nmid M_x$, it fixes some letter of $O_x$. Conjugate in $J$ so it fixes $x$. It now normalizes $D_x$. The cyclic intersection bound gives at least $u_x^2/r_x\ge n^{0.32}$ fixed letters of $I_x$, hence at least that many in $O_x$ before conjugation. See [Fixed](RegularCells/Fixed.lean), [Transfer](RegularCells/Transfer.lean) and [Orbit](RegularCells/Orbit.lean).

If $p$ divides the order of some $w\in J$ of displacement at most $n^{0.100}$, the short-order test gives $|w|\le n$. Taking the appropriate power gives $v$ of order $p$ and displacement at most $n^{1.285}$. The fixed-point test permits at most $n^{0.541}$ fixed letters. By the preceding counting argument some prime $p\mid u_x$, hence $p\mid r_x$, must therefore be missing from the orders of **all** such $w$. This is [RegularCells.forced](RegularCells/Prime.lean).

## Ruling out the missing prime

There are two separate costs, each small enough.

First, let $Q$ be any finite group of size at most $\exp(L^{3.998})$, where $L=\log n$. For every generating set and every prime $p\mid |Q|$ there is an element of order divisible by $p$ at word distance at most $n^{0.0003}$. Use the growth certificate with exponent $3.999$ at radius $R=\exp(L^{0.9999}/4)$. Its small growth condition holds since $0.9999\cdot3.999>3.998$. In its series look at the first step $A\triangleleft B$ for which $p\mid |B|$. Cauchy's theorem gives an element of order $p$ in $B$ whose image in $B/A$ still has order $p$. Either every coset has a representative of length at most $R^{1/10}$ or the quotient is cyclic with a generator represented in that ball. In either case a word in that ball has order divisible by $p$. This uses normality, which we could discard when estimating the cost of a series earlier. See [Series](SeePrime/Series.lean) and [Short](SeePrime/Short.lean).

Now take $Q$ to be the image of the setwise stabilizer of $I_x$ in $J$ acting on $I_x$. As $Q$ contains $D_x$, its order is a multiple of $r_x$. Select one lift per element of $Q$. Values of those lifts on the at most $\lceil 4L\rceil$ base points determine the permutation on $I_x$. Hence $|Q|\le n^{\lceil 4L\rceil}\le\exp(L^{3.998})$. This works even with base points outside the cell. See [Image](SeePrime/Image.lean).

Second, the orbit $O_x$ splits into cells of the same size $r_x\ge n^{0.4505}$. There are at most $n^{0.5495-0.4505}=n^{0.099}$ of them. Using the displacement bound $n^{0.0005}$ on the generators of $J$, we reach each cell from the initial one at cost at most $n^{0.0995}$. Consecutive representatives give Schreier generators of the stabilizer of displacement at most $2n^{0.0995}+n^{0.0005}\le n^{0.0996}$. Use their images to mark $Q$. The element detecting $p$ lifts at displacement at most $n^{0.0003+0.0996}\le n^{0.100}$, and its order still has $p$ as a divisor. This contradicts the missing prime. See [Reach](SeePrime/Reach.lean), [Generate](SeePrime/Generate.lean), [Words](SeePrime/Words.lean) and [Order](SeePrime/Order.lean).

Thus [SeePrime.required](SeePrime/Result.lean) adds the following condition to both alternatives of the fourth restart. **Every element of either normal subgroup of displacement at most $n^{0.55}$ has order at most $n$.** The proof of this condition does not require the multiplicity estimates. We next investigate the normal subgroups that these bounds allow.

## The coprime part of the normalizer argument

Suppose $J\le S_n$ normalizes an abelian subgroup $V$ and each $1\ne v\in V$ fixes at most $F$ letters, where $n^2 F^k<n^k$ for a positive integer $k$. Let $G$ be the automorphism group induced on $V$ by $J$. Put $T_x=V_x$ for the subgroup fixing $x$. The collection of these subgroups is permuted by $G$, has size at most $n$, and every $T_x$ has index at most $n$. Let $q$ be a prime not dividing $|V|$.

### Two elementary facts about coprime automorphisms

An abelian group $D$ acting by automorphisms on a finite abelian group $B$, with $(|D|,|B|)=1$, has both of the following properties.

* There is a vector $w$ in $B$ such that an element of $D$ fixing $w$ acts trivially throughout $B$.
* We can choose at most $\log_2 |B|$ nonidentity vectors $w_i$ such that for each $a\in D$ acting nontrivially on $B$, some $w_i$ belongs to $(a-1)B$.

Indeed use additive notation and split $B$ whenever an $a$ has a nonzero proper fixed subgroup. The splitting is
$$
             B=\ker(a-1)\oplus (a-1)B.
$$
The intersection is trivial since $ay=y+x$ with $ax=x$ gives $|a|x=0$. The cardinalities multiply to $|B|$. Both summands are invariant. At a nontrivial terminal summand, an element acting nontrivially has no nonzero fixed vector and its difference from the identity maps onto the summand. Take one nonzero vector from each such summand for the list, and their sum for $w$. The proof only requires that the automorphisms commute on $B$.

Consequently a group of nilpotency class at most two acting faithfully and coprimely on $B$ has order at most $|B|^2$. Apply the first assertion to its derived subgroup, then to the stabilizer of the resulting vector. That stabilizer is abelian since its commutators lie in the derived subgroup and fix the vector.

### Bounding the relevant sections

Let $D\le G$ be a $q$-group of nilpotency class at most two. For any abelian $A\le D$ choose the list above in $V$. Its length is at most $n^2$, since $|V|\le n^n\le 2^{n^2}$. Choose $k$ letters so their common stabilizer $T$ in $V$ contains no entry of this list. The union bound excludes at most $n^2F^k$ ordered tuples. Thus
$$
              a\in A,\quad (a-1)V\subseteq T\quad\Longrightarrow\quad a=1 .
$$
First do this for $A=D'$. Let $N$ be the subgroup of $D$ acting trivially modulo $T$, meaning $(a-1)V\subseteq T$. Its commutators lie in $N\cap D'=1$, so $N$ is abelian. Do this a second time with $A=N$, obtaining $T'$. Let $P\le D$ stabilize $T\cap T'$. Its translates are intersections of $2k$ letter stabilizers. Then $[D:P]\le n^{2k}$ and $P$ acts faithfully on $V/(T\cap T')$, of size at most $n^{2k}$. Hence $|D|\le n^{6k}$.

Now every elementary abelian $q$-section of $G$ has order at most $n^{6k}$. Indeed a Sylow $q$-subgroup of the numerator maps onto the section. By the abelianization lemma proved in Maximal/Section.lean, this Sylow subgroup has a subgroup of class at most two of order at least that of the abelianization.


The decomposition is proved in [Split](CoprimeOrbit/Split.lean), [Join](CoprimeOrbit/Join.lean), [Regular](CoprimeOrbit/Regular.lean) and [ClassTwo](CoprimeOrbit/ClassTwo.lean). The abstract stabilizer assumptions are [Profile](CoprimeOrbit/Profiles.lean). [Observe](CoprimeOrbit/Observe.lean) uses the two samples. The section bound is [Profile.sections](CoprimeOrbit/Sylow.lean).


## One small conjugacy class

**Claim.** Suppose $J\le S_n$ normalizes a nontrivial abelian subgroup $V$ and each $1\ne v\in V$ fixes at most $F$ letters, where $n^2 F^k<n^k$ for a positive integer $k$. Then for $d$ with $2^d>n^{6k+4}$ some nonidentity member of $V$ has at most $n^{3d+1}$ conjugates under $J$. In particular, $k=8$ works for $n>1$ and $F\le n^{0.533}$. This is more than enough for a contradiction to the conjugacy lower bound $\exp((\log n)^{2.9965})$ when the whole normal subgroup has displacement at most $n^{1.092}$.

If the order of $V$ is even, replace $V$ by its nontrivial subgroup of elements killed by 2, and take $q=3$. Otherwise take $q=2$. Thus $q$ is prime to $|V|$. Apply the section bound above to this subgroup and prime. As before $G$ is the automorphism image and $T_x$ are the letter stabilizers.

### Descent on the letter stabilizers

Keep $H\triangleleft R\le G$ with $R/H$ elementary abelian of exponent dividing $q$, an $H$-orbit $Y$ of letter stabilizers preserved by $R$, and a nonzero $H$-invariant subgroup $W\le V$ such that
$$
                  W\cap\bigcap_{T\in Y}T=0 .
$$
Initially $H=R=G$. Choose $W$ minimal nonzero invariant and any orbit containing a $T$ not containing $W$. Such a $T$ exists by faithfulness on the original letters. Minimality gives the intersection condition. If $|Y|=1$, then $|W|\le n$, and any nonzero vector there has at most $n[G:H]$ images.

Otherwise take a point $x$ in $Y$ and fix it in both groups. This preserves the quotient order $b=[R:H]$ since the orbits coincide. If every new $H_x$-orbit in $Y$ has size at most $3|Y|/4$, keep this step. Otherwise pick $y$ in the unique larger orbit. Normality implies $R_x$ preserves that orbit, so fixing $y$ as well preserves the quotient order. For $q=3$, stop at this pair if every $H_{x,y}$-orbit in $Y$ has size at most $3|Y|/4$. Otherwise pick $z$ in the unique larger orbit and fix it too, again preserving the quotient order.

If no shrinking step was taken, we have an ordered $q$-tuple of distinct points in an $H$-orbit containing more than half of $Y^q$, by multiplying the successive orbit sizes. Thus a cyclic rotation of this tuple belongs to the same orbit. Keep the pointwise stabilizer in $H$ and allow cyclic rotations in $R$. The quotient order increases by a factor $q$. The new quotient is elementary abelian, since it embeds in the product of the old one and a cyclic group of order $q$.

Write $H_1\triangleleft R_1$ for the groups just obtained. In all cases $[H:H_1]\le n^3$. Choose a minimal nonzero $H_1$-invariant subgroup $W_1\le W$. Some $T\in Y$ fails to contain $W_1$. Take $Y_1=H_1T$. Minimality gives the intersection condition again. Restrict $R_1$ to the setwise stabilizer of $Y_1$, losing at most $|Y|/|Y_1|$ in the quotient, since its translates are disjoint or equal by normality.

Consequently $b/|Y|^4$ at least doubles. Indeed the factor before restriction is $q\ge2$ or the orbit size has fallen by a factor at least $4/3$, and $(4/3)^3>2$. Initially this ratio is at least $1/n^4$, and the section bound keeps it at most $n^{6k}$. Thus there are fewer than $d$ steps. The singleton case gives the claimed orbit bound.

The argument only bounds one class. A uniform upper bound on the entire automorphism image is unnecessary for the diameter application.

The rotation choice is [Turn.Place.choose](Turn/Choose.lean). The invariant subgroups are in [Windows](Turn/Windows.lean), the estimate in [Turn.descend](Turn/Descend.lean). [Turn.normalizer_bound](Turn/Theorem.lean) applies to any finite ambient group acting on $n$ letters, with no faithfulness assumption on the ambient action.


## From one short element to a contradiction

Use the alphabet $U$ and the vector from [Intersections.required](Intersections/Result.lean). Write $J=\langle U\rangle$ and let $D$ be displacement at that vector. The theorem [NoAbelian.required](NoAbelian/Result.lean) proves three further restrictions on a counterexample at exponent $4.798$.

1. Inside either commuting normal closure, elements of displacement at most $n^{0.55}$ have order at most $n^{0.533}$.
2. If an abelian normal subgroup of $J$ is contained in the ball of displacement $n^{1.092}$, it is trivial.
3. Every nonidentity element of every abelian normal subgroup of $J$ has displacement **greater** than $n^{0.520}$. The subgroup need not be inside either of the two normal closures. In particular the intersection of the two has no such short element.

Here is the argument. The first conclusion follows from [SeePrime.order](SeePrime/Order.lean), which gives order at most $n$. If the order exceeds $n^{0.533}$, all periods are proper since every orbit has size less than $n^{0.533}$. These periods divide the order so there are at most $n^{0.01}$ of them for large $n$. Each corresponding power costs at most $n^{1.083}$, so fixes fewer than $n^{0.533}$ letters. Their fixed sets cannot cover all $n$ letters. See [Order](NoAbelian/Order.lean) and [Tight](NoAbelian/Tight.lean).

The second conclusion uses [Turn.normalizer_bound](Turn/Theorem.lean) with $k=8$ and $d=52t$, where $n<2^t$ and $t\le4\log n$. The resulting upper bound for the number of conjugates contradicts the lower bound under $U$ in a first failure. See [Eliminate](NoAbelian/Eliminate.lean).

For the third, suppose $g\ne1$ has displacement at most $n^{0.520}$ and its normal closure $V=\langle g^J\rangle$ is abelian. The same conjugate lower bound and the fixed point test give a pair with $g$ on both sides. This allows the first conclusion to be applied to $V$ itself. The shortening argument already proved at scale $0.037$ shows that $V$ is generated by elements of displacement at most $n^{0.521}$. By the volume bound, at most $\lceil 2n^{0.037}\rceil$ of them suffice. Otherwise successive choices outside the subgroup generated so far give too many distinct short binary products. Since the generators commute and have order at most $n^{0.533}$, every element of $V$ costs at most
$$
          \lceil 2n^{0.037}\rceil n^{0.533} n^{0.521}\le n^{1.092}.
$$
Now use the second conclusion. See [Single](NoAbelian/Single.lean), [Greedy](NoAbelian/Greedy.lean), [Abelian](NoAbelian/Abelian.lean), [Volume](NoAbelian/Volume.lean), and [Lone](NoAbelian/Lone.lean). The numerical slack in this last estimate is $0.001$.

The next step forces large conjugacy classes by using this result on a centre. There is no assumption in the formal result that the two normal closures are solvable.


## Conjugacy in the first normal closure

Put $H=\langle a^J\rangle$, $K=\langle b^J\rangle$. The [first normal closure](InnerClass/Mark.lean) has a marking of at most $1+\lceil 2n^{0.037}\rceil$ letters of displacement at most $n^{0.312}$, including the identity. Use the shortening of normal generators followed by the binary product bound to choose the marking.

We need a lower bound for conjugacy **by $H$**. Each $1\ne p\in H$ of displacement at most $n^{0.51}$ has more than $n$ conjugates by $H$. If all of $H$ has displacement at most $n^{0.85}$ then this holds for every nonidentity element of $H$. See [InnerClass.rich](InnerClass/Count.lean).

Suppose instead that $p$ has at most $n$ conjugates by $H$. Put $V=\langle p^J\rangle\le H$. Every $J$-conjugate of $p$ then has at most $n$ conjugates by $H$, since $H$ is normal. Take the short generators of $V$ obtained above, and choose at most $\lfloor16L\rfloor$ probes among them detecting centralization of $V$ by elements in the relevant ball. Take each of the more than $\exp(L^{2.9965})$ distinct conjugates of $p$ by $U$ and record the effect of its inverse on the probes by conjugation. There are at most $n^{\lfloor16L\rfloor}$ records, so two different elements have identical records. See [Detect](InnerClass/Detect.lean).

Their difference is in the centre of $V$, an abelian normal subgroup of $J$. In the first case it has displacement at most $n^{0.52}$. In the second case the whole centre has displacement at most $n^{0.85}$. Both conclusions contradict the abelian obstruction. See [Centre](InnerClass/Centre.lean).

## One short walk for many conjugation tests

For a finite group marked by $T\ni 1$ with $t=|T|$, multiply $4tm^4+1$ independent uniform letters. For any $p$ with at least $m$ conjugates under $\langle T\rangle$, the resulting random conjugate of $p$ has all atoms at most $2/m$. The walk need not be symmetric. The same list of products realizes all the tests simultaneously. See [Words](ClassWalk/Words.lean) and [Decay](ClassWalk/Decay.lean).

For a distribution $\mu$ of conjugates, let $E=\sum\mu^2$, and $E'$ the energy after one more letter. For every $z$ and $a\in T$,
$$
  (\mu(z)-\mu(a^{-1}za))^2\le 4t(E-E').
$$
Indeed the squared difference is at most four times the sum of squared deviations of the $t$ values at $z$ from their mean, since $1\in T$. Now sum over $z$. See [Variance](ClassWalk/Variance.lean). If some atom exceeds $2/m$, an edge must have oscillation at least $1/m^2$. Otherwise start at this atom and add one neighbour at a time, until $m$ points all have mass greater than $1/m$. This contradicts total mass one. See [Orbit](ClassWalk/Orbit.lean) and [Grow](ClassWalk/Grow.lean). The maximum never increases, so the energy loss forces the asserted bound.

Use $m=\lceil 2n^{0.15}\rceil$ with the preceding marking of $H$. The cost of every product is at most $n^{0.96}$ for large $n$, since $0.312+0.037+4(0.15)=0.949$. Let $w_i$ be the inverses of all products, with multiplicities. For every $j$ and every $p$ in the preceding conjugacy test, the fraction of $i$ for which $w_i w_j^{-1}$ commutes with $p$ is at most $n^{-0.15}$. See [Price](ClassWalk/Price.lean) and [Tests](ClassWalk/Tests.lean).

## Excluding two large commuting families by counting incidences

The first normal closure $H$ contains no two families $U,V$ of more than $n$ elements each, all of displacement at most $n^{0.49}$, such that every $u\in U$ commutes with every $v\in V$. If all of $H$ has displacement at most $n^{0.85}$, the same holds with no cost restriction on the families. See [Incidences.main](Incidences/Exclude.lean).

Write $M=\langle V\rangle$, $B=n^{0.4645}$, $D=n^{0.0685}$, and $F=DB=n^{0.533}$. At least half of the letters $x$ have both $|Kx|\ge B$ and $|Mx|\ge B$, by the mean reciprocal orbit bound applied to $V$ and the earlier bound on $K$. Call these letters good.

At each good $x$ the orbits $K(ux)$, for $u\in U$, are all contained in a common set of fewer than $F$ letters. Indeed two distinct members of $V$ agree at $x$, so they agree on every $K(ux)$ by commutation. Each of these orbits has size $|Kx|$, since $H$ commutes with $K$. There are at most $D$ such orbits. Thus at least $|U|^2/D$ ordered pairs $u,v\in U$ give $p=v^{-1}u$ with $px\in Kx$. See [Squares](Incidences/Squares.lean) and [Local](Incidences/Local.lean).

Let $w_1,\ldots,w_r$ be the list from the class walk. For each letter $t$, let $r_t$ count the indices $j$ with $w_j t$ good. The $M$-orbits through these images lie in $Ht$, of size at most $F$, and each has at least $B$ letters. Thus at least $r_t^2/D$ ordered pairs $i,j$ have images in the same $M$-orbit. For $x=w_jt$ and $q=w_i w_j^{-1}$, this means $qx\in Mx$. With $p$ as above we have $pqx=qpx$. Indeed, writing $px=ax$ and $qx=bx$ for $a\in K$ and $b\in M$ gives
$$
 pqx=bpx=bax=abx=aqx=qpx.
$$
Here $p$ commutes with $M$, $q$ commutes with $K$, and $M$ commutes with $K$. Since $\sum_t r_t\ge nr/2$, the proportion of agreements, over $u,v,i,j,x$, is at least $1/(4D^2)$. See [Column](Incidences/Column.lean) and [Lower](Incidences/Lower.lean).

The diagonal $u=v$ accounts for less than $1/n$. Off the diagonal, the class walk bounds the proportion of pairs with $pq=qp$ by $n^{-0.15}$. Otherwise $(qp)^{-1}pq$ is a nonidentity element of displacement at most $n^{1.11}$, so it fixes fewer than $F$ letters. Thus the total proportion is at most $3n^{-0.15}$, impossible since $D^2=n^{0.137}$. See [Upper](Incidences/Upper.lean), [Bound](Incidences/Bound.lean), and [Room](Incidences/Room.lean).

## Forcing growth inside the first normal closure

Mark $H$ by the preceding generators of cost at most $n^{0.312}$. The order test on $H$ applies to all words of length at most $n^{0.20}$, since their displacement is at most $n^{0.512}$. Apply the growth alternative [SeriesCost.alternative](InsideGrowth/Alternative.lean). Either the ball gives enough elements after pinning, or every element of $H$ is a word of length at most $n^{0.534}$. In the latter case all displacements in $H$ are at most $n^{0.846}$. We exclude this case as follows.

Put $F=\lfloor n^{0.533}\rfloor$. Every nonidentity element fixes at most $F$ letters. Two commuting subgroups cannot both have order greater than $n$ by the preceding count. In particular abelian subgroups have order at most $n$. In a subgroup of nilpotency class at most two the derived subgroup is abelian. Three pins kill this derived subgroup. Indeed, for a subgroup of order $h$ the mean point stabilizer order is at most $1+hF/n$. Starting from $h\le n$, three successive applications give order less than two since $nF+F^2(F+1)<n^2$. The stabilizer of the three pins in the class-two group is therefore abelian. This bounds the class-two group by $n^4$ and, by the earlier maximal-section argument, bounds all abelian sections by $n^4$. See [Three](Amplify/Three.lean), [Bounds](Amplify/Bounds.lean), and [Cross](Amplify/Cross.lean).

Apply the orbit induction [SparseAction.estimate](SmallAction/Size.lean) with $b=n^4$. It gives $|H|\le n^{140s+8}$ where $n<2^s$ and $s=O(\log n)$. This contradicts the $\exp(L^{2.9965})$ lower bound. See [Order](Amplify/Order.lean) and [Limit](Amplify/Limit.lean).

Thus we have the growth alternative giving at least $\exp(L^{3.998})$ elements of $H$ of displacement at most $n^{0.3125}$ after pinning any $L^{2.996}$ letters. See [Amplify.prepare](Amplify/Plenty.lean).

## The final tree and the sub-five bound

Take as blocks all $K$-orbits of at least $\lceil n^{0.4645}\rceil$ letters. They cover at least half the letters, and every orbit has fewer than $n^{0.533}$ letters, so there are enough blocks. They are permuted by $H$. A single pin controls each block, since an element commuting with $K$ and fixing $x$ fixes $Kx$ pointwise. See [Chart](OrbitPins/Chart.lean).

Run the family-valued tree on this action, using the pinned families in $H$ and the new exclusion of two commuting families. See [Model](OrbitPins/Model.lean). Refinement applies after rescaling displacement by $n^{0.372}$. It only needs the order bound up to displacement $n^{0.512}$. Take $\lceil n^{0.0685}\rceil$ blocks as the target. The cost inequality
$$
  0.312 + 2(0.533-0.4645)+0.005 = 0.454 < 0.49
$$
leaves room for the constant factors. This gives a nonidentity element of displacement at most $n^{0.49}$ fixing at least $n^{0.533}$ letters, contrary to the original test. See [Contradiction](OrbitPins/Contradiction.lean).

The theorem [OrbitPins.eventually_small](OrbitPins/Diameter.lean) therefore bounds the diameter by $n^{4.798}$ for all sufficiently large $n$. The finite initial segment is absorbed in one absolute constant. The conclusion gives a word in the original generators and their inverses for each group element, with no weight restriction on the generating set.

