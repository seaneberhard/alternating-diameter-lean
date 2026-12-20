# An explicit exponent for the alternating-group diameter

This supplement proves the following statement in Lean 4.36.0.

For every natural number n and every generating subset S of Alt(n),

    diam Cay(Alt(n), S) ≤ C₀ n^75000.

The theorem also gives a word in S and its inverses of at most this length
for each element. It includes the trivial groups. S may be asymmetric and
there is no constraint on its size. No assumption about a random walk
on S is needed.

The statement is `Babai.alternating_powergap` in [Bridge.lean](Bridge.lean).
[Bridge.report](Bridge.report) records the printed statements, definitions
of the constants and the axiom checks. The only axioms reported are
`propext`, `Classical.choice` and `Quot.sound`.

See the [reading note](note/explicit-exponent.pdf) for the estimates and
the dependence on growth. Its [editable source](note/explicit-exponent.tex) is included.

The [main argument](../notes/from-growth-to-polynomial-diameter.pdf) gives the underlying constructions.

## What a power above two buys

Take L = log n for n > 0 and E(r) = log |B(r)|, with radius rounded down
and identity allowed for padding. The initialization theorem requires
E(r) ≥ A L², A = 36·10^180·⌈exp(5·10^7)⌉. Suppose a uniform lower bound gives

    E(r) ≥ c (log r)^α     for 1 ≤ r < diam.

If α > 2, any fixed ε > 0 suffices for r = n^ε once

    L ≥ (A/(c ε^α))^(1/(α−2)).

When diam ≤ r the result already follows. Inverting the lower bound gives
the sufficient volume radius exp((A/c)^(1/α) L^(2/α)), subpolynomial in n.
For α = 2 the same calculation charges √(A/c) in the exponent.
This saving applies to the volume input. The tuple and stabilizer
operations still cost a fixed polynomial.

[PowerBound.lean](PowerBound.lean) proves the conditional diameter theorem
for every c > 0 and α > 2. Here ε = 15,011 already pays for tuple
initialization. The factor C₀ is the ceiling of exp(T exp T), with
T the maximum of 10^60, exp(10^8) and the threshold above. Small degrees use the
elementary n^n bound, and degree zero is handled separately.

[Bridge.lean](Bridge.lean) discharges this hypothesis by applying
`BGT.Gap.Power.certified_endpoint.simple` with the same word ball.
It uses the positive coefficient `BGT.Gap.Power.commonCoefficient`
and α = 1 + 3000000/1900000 = 49/19. Thus 2/α = 38/49.
The source of the growth theorem is
[PowerGap.Main](https://github.com/seaneberhard/finitary-gromov-lean/blob/069ef8c1b3e02d17b861e7c13d0e0d0b7aee2318/powergap/PowerGap/Main.lean#L19-L22).

The size of the original setup parameter is visible in the exact coefficient.
The definitions in [DivisorScale](https://github.com/seaneberhard/finitary-gromov-lean/blob/069ef8c1b3e02d17b861e7c13d0e0d0b7aee2318/powergap/PowerGap/DivisorScale.lean#L23-L33),
[ExactPacking](https://github.com/seaneberhard/finitary-gromov-lean/blob/069ef8c1b3e02d17b861e7c13d0e0d0b7aee2318/powergap/PowerGap/ExactPacking.lean#L24-L70)
and [Slots](https://github.com/seaneberhard/finitary-gromov-lean/blob/069ef8c1b3e02d17b861e7c13d0e0d0b7aee2318/powergap/PowerGap/Slots.lean#L18) give

    b = 6,000,001 + 2^(2^3800)
    M = 4 (2 · 10^9 + (b^3000001)^3000000)^2
    c = M / (100 (10^10 M)^α).

This affects the threshold T and the prefactor C₀. The exponent 75,000 is
independent of b.

## Cost of the diameter argument

Each cost is a contribution to the exponent of n. The statements in
[Sharp.lean](Sharp.lean) combine the following rounded bounds.

| Stage | Cost |
| --- | ---: |
| Volume and first tuple law together | 15,011 |
| Reaching level ⌈L⁴⌉ | 9,969 |
| Everything after that level | 49,000 |
| Total before final rounding | 73,980 |

The 49,000 allowance after level ⌈L⁴⌉ covers these costs.

| Stage | Cost |
| --- | ---: |
| Short word selection | 10,010 |
| Volume and tuple promotions | 2,106 |
| One final step | 1 |
| Finishing once volume or fixed points suffice | 36,800 |

Rounding gives 75,000. No optimality is claimed.

## Where the savings come from

* [FastStart](Quantitative/FastStart.lean) and [Quick](Quantitative/Quick.lean)
  pay for the tuple laws in six intervals, with a smaller permutation action
  if one of the intervals fails. A larger initial log-volume coefficient
  permits a jump at level ⌈L/10⁶⌉ + 1. The fixed starting level is 15,000.
* [Broad](Quantitative/Broad.lean) and [Surface](Quantitative/Surface.lean)
  allow an exit at n^0.895 fixed points.
  [Scaled](Quantitative/Scaled.lean) and [Narrow](Quantitative/Narrow.lean)
  use a shorter segment of each cycle. Two tests needing 6q hits still
  have at least 25q hits in expectation before losses. This reduces the
  exponent for selecting the powers to 10,000.
* [Multiscale](Quantitative/Multiscale.lean) bounds a fractional moment by
  summing truncated differences at several list lengths.
  [Divisors](Quantitative/Divisors.lean) and [Periods](Quantitative/Periods.lean)
  reduce the number of independent predictions to two.
  [Residual](Quantitative/Residual.lean) bounds the mixed terms in the
  conditional Gram matrix before counting patterns.
  [Wide](Quantitative/Wide.lean), [WideForecast](Quantitative/WideForecast.lean)
  and [WidePromotion](Quantitative/WidePromotion.lean) combine the estimates.
  [Account](Quantitative/Account.lean) pays separately for log E and log k.
* [Moments](Quantitative/Moments.lean) and [Records](Quantitative/Records.lean)
  test each candidate by summing the logarithms of max(1, n p) for the
  proposed image's conditional probability p. [Schedule](Quantitative/Schedule.lean)
  uses more samples for the early labels of a restriction. With Dᵢ = E − iL,
  the entropy loss at position i is at most 5.405 γ E L/Dᵢ. In
  [Entropy](Quantitative/Entropy.lean) the sum telescopes using
  L/Dᵢ ≤ log Dᵢ − log Dᵢ₊₁. At E ≥ n^d the resulting gain is
  γ = d / (29 log(32/d)).
* [Paths](Quantitative/Paths.lean) and [Amplify](Quantitative/Amplify.lean)
  produce a large orbit from four permutations. [Fine](Quantitative/Fine.lean)
  and [Terminal](Quantitative/Terminal.lean) give the simultaneous orbit
  and restriction estimates. [Sweep](Quantitative/Sweep.lean) bounds the
  cost of iterating the gain by 1900 + 87 (log(32/d))², starting at d = 10⁻⁷.

## Reproducing the checks

The supplement uses the original diameter sources in the parent directory.
Their hashes match [revision 2f740608](https://github.com/seaneberhard/alternating-diameter-lean/tree/2f7406082e8130b5c10097a6de124c96540e0c7f).
It also needs the [PowerGap project](https://github.com/seaneberhard/finitary-gromov-lean/tree/069ef8c1b3e02d17b861e7c13d0e0d0b7aee2318/powergap).
From the root of alternating-diameter-lean, use an unused directory for the
pinned growth checkout. These commands require Python 3, Git, elan, Lake
and the Unix patch utility.

```sh
git clone --no-checkout https://github.com/seaneberhard/finitary-gromov-lean.git ../diameter-growth
git -C ../diameter-growth checkout --detach 069ef8c1b3e02d17b861e7c13d0e0d0b7aee2318
python3 explicit/check.py ../diameter-growth/powergap
```

If you already have that revision, pass its `powergap` directory to the
last command. Building from source can take a long time. The Python
script checks the source hashes and stages the diameter project in
a fresh temporary directory. It builds `PowerGap.Main` in its pinned
Lake environment. Lake may fetch dependencies and update build caches
in the growth checkout. The original diameter sources are never edited.

The checker compiles the local modules in dependency order. It compares
the printed statements and axiom report byte for byte, then runs
`leanchecker --fresh -v Bridge`. This last step replays the complete
import closure and can take substantial time and memory. The
[replay record](Bridge.replay) is from the run for this supplement.

Use `--prepare-only` to check the inputs and apply the port without
building. Use `--no-replay` to omit only the additional kernel replay.
If PowerGap.Main is already compiled, `--prebuilt` accepts a matching
Lean 4.36 PATH and LEAN_PATH. The source hashes are still checked.

[lean436.patch](lean436.patch) contains the compatibility edits to eleven files in
the diameter project, originally written for Lean 4.34.0-rc1. They concern
the strong induction case name, product lemmas, two deprecated lemmas and
an elaboration issue with a large numeral. The compatibility changes leave the statements unchanged.

[tuning.patch](tuning.patch) then changes five staged modules. The initial
tuple level is 15,000, the stride is the smaller of ⌊k/10,000⌋ and
⌈max(10⁶, log log n)⌉, and the width at stride j is j + 30. The patch also
supplies the revised inequalities and checks that the original startup
theorem can still be applied with its larger initial level.

The checker treats warnings as errors in every staged file, including the
ported proof and the new numerical supplement.

The proof uses Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
and the GrowthGap dependency at 2e68fdef246ac4b50fc6c8b9e72a158409d532f5.
