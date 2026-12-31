# Alternating group diameter below five

## Lean theorem for exponent 4.798

The [verified project](verified/) proves that one absolute constant $C$ suffices for a diameter bound of $C n^{4.798}$ for every degree and every generating set of the alternating group. For all sufficiently large degrees the coefficient can be taken to be one. The [final theorems](verified/Diameter.lean) include the growth argument and use only the standard Lean axioms.

[**Reading copy**](verified/Reading.pdf) · [Proof guide](verified/Guide.md) · [Build instructions](verified/#checking-the-certificate) · [Axiom checks](verified/verification/Diameter.txt) · [Kernel replay of the diameter argument](verified/verification/Training.txt)

## Earlier proposal for exponent 4.582

[**Working paper**](alternating-diameter.pdf) · [**Supplement for 4.582**](mixing-by-degree/study-twist71.pdf) · [LaTeX](paper/study-draft60.tex) · [Numerical checks](paper/numerical-checks.txt) · [Lean companion](lean/) · [Ordinary climb](lean/#uniform-growth-of-tuple-length) · [Accelerated block](lean/#one-accelerated-block) · [Interval and exits](lean/#an-interval-of-accelerated-steps) · [Three factors](lean/#three-factors-from-a-coset)

The [working paper](alternating-diameter.pdf) and the [twelve-page supplement](mixing-by-degree/study-twist71.pdf) give a proposed bound of $C n^{4.582}$ for the undirected diameter of the alternating group on $n$ letters, uniformly over all generating sets. Each generator and its inverse costs one letter.

The paper proves the intermediate estimates for the original exponent **4.59**. The supplement changes the construction in Lemma 5.2(ii). It uses walks of different lengths to mix different parts of a tuple distribution. Inclusion and exclusion on the letters with bad trajectories controls the error. Sections 10–11 of the supplement explain the new parameters and starting cases. See [the tables and checks](mixing-by-degree/) to reproduce the calculation.

The [earlier supplement](longer-tuples/study-twist66.pdf) gives **4.585**. You can skip it when reading the argument for **4.582**.

**Proof status.** The paper gives a mathematical argument. The full proof still needs independent review and an end-to-end formalization. The Lean companion proves selected lemmas. The Python checks verify the numerical inequalities under the reductions in the paper. The [verified proof](verified/) above gives the exponent **4.798**. The **4.582** claim in the paper and supplement remains open in Lean.

## A route through the paper

Page 1 gives a guide to the proof and page 3 explains the cost calculation. Part I seeks an element of order greater than $n$ close to the identity. If it finds one, short powers and conjugates supply the mixing estimates on ordered tuples. Part II rules out the remaining case. To read the group theory first, start with Proposition 17.1 and then read Part II.

| Step on the main route | Where to look | Contribution to the exponent, rounded up |
| --- | --- | ---: |
| Start from the short element and mix tuples of length about $n^{0.036}$ | [Section 13](paper/study-arithmetic57.tex) | 1.464875 |
| Accelerate the trace estimates and finish with the ordinary climb | [Section 14](paper/study-higharith60.tex) and [Section 4](paper/study-terminal28.tex) | 2.624625 |
| Pass from mean square displacement to diameter | [Section 4](paper/study-terminal28.tex) | 0.5 |
| **Total** | | **4.589500** |

The table reproduces the calculation in the original paper. In the supplement the second contribution drops to **2.616707**. The revised total, rounded up term by term, is

$$
1.464875+2.616707+0.5=4.581582.
$$

This leaves room below 4.582 for factors of size $n^{o(1)}$. Other cases have their own estimates. In particular, the preliminary bound used in Part II for smaller alternating groups is proved separately in Part I.

The new ingredient in version 60 appears in [Lemma 5.4](paper/study-core60.tex). A short walk succeeds from every point on a sufficiently large orbit. The [tuple construction](paper/study-leaf60.tex) can then fix all smaller orbits pointwise. When a conjugating word takes a further point into a small orbit, the inverse conjugator puts it back in place. Tracking this event separately in [Section 5.8](paper/study-routes60.tex) allows three repetitions to reduce its probability to its cube, up to the error terms there.

The paper builds on [Thomas’s short conjugates and short powers](https://github.com/seaneberhard/alternating-diameter-lean/blob/68f4ee8c7e0fc3012fe56fd63432316b473a3ac4/diameter/notes/short-conjugates.pdf), [Ao’s trace argument](https://hexagonmath.org/2612.09103v2), and [Bucić, He and Kučerák’s tuple estimates](https://hexagonmath.org/2612.04299v2). It uses the [growth theorem and the short subnormal series criterion](https://github.com/seaneberhard/finitary-gromov-lean/tree/0fe185dd6b61c26abff04993e661795bbb35a7a9) at exponent 3.999. The [bibliography](paper/study-refs42.tex) identifies the versions.

## A shorter argument for Section 3

The [eight-page note](lean/One-trace-step-v64.pdf) gives another proof of Lemmas 3.1 and 3.2. The idea is to cut a permutation into paths. Permuting the paths at each depth can be corrected at the ends so that the resulting permutation is conjugate to the original. This replaces the character estimate for permutations with cycles of equal size. An alternating sum over pairs of letters then gives the multiplicities used to shorten the tuples.

For the finite statement in Lean, see [Ten.Harmonic.advance](lean/Ten/Advance.lean) for the accelerated step and [Ten.Harmonic.ordinary](lean/Ten/Ordinary.lean) for the ordinary step. The [LaTeX source](lean/One-trace-step-v64.tex) builds independently of the main paper.

The [ordinary iteration](lean/Ten/OrdinaryChain.lean) tracks the integer powers of a single law. For the [accelerated iteration](lean/Ten/TestedChain.lean), one initial trace bound, a support bound, a coset estimate and a single fixed-letter test supply all the trace inputs. Both results take explicit numerical inequalities as hypotheses. The asymptotic choice of parameters for the full schedule remains on paper.

## Reproducing the checks

From this directory, use Python 3.11 or later with assertions enabled. All six programs use only the standard library.

```sh
(cd paper && python3 study-check60.py && python3 study-cost60.py)
(cd longer-tuples && python3 study-check66.py && python3 study-cost66.py)
(cd mixing-by-degree && python3 study-check71.py && python3 study-cost71.py)
```

For the 4.582 calculation, the [first program](mixing-by-degree/study-check71.py) checks 1,948 local improvements, 79 routing codes, 1,708 trace intervals and the starting cases. The [second](mixing-by-degree/study-cost71.py) checks the arithmetic in Part II. The [recorded output](mixing-by-degree/study-audit71.txt) includes the main-route cost and the auxiliary cases.

For the 4.59 paper, the [first program](paper/study-check60.py) checks 1,948 local improvements, 76 routing codes and 1,643 trace intervals. The [second program](paper/study-cost60.py) checks the arithmetic in Part II. Keep the four CSV files in the same directory. The [recorded output](paper/numerical-checks.txt) gives the bounds for the different cases.

To rebuild the PDF with TeX Live and latexmk, run

```sh
(cd paper && latexmk -pdf -no-shell-escape study-draft60.tex)
```

The numbers in the input filenames record earlier revisions of the sections. The main PDF and tables are version 60. The earlier supplement is version 66. The mixing-by-degree supplement and its revised tables are version 71. The [Lean companion](lean/) is version 86 and also includes a stronger form of the involution estimate in Lemma 7.4. This improvement leaves the final exponent unchanged.
