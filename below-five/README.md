# Alternating group diameter below five

[**Read the working paper**](alternating-diameter.pdf) · [LaTeX](paper/study-draft60.tex) · [Numerical checks](paper/numerical-checks.txt) · [Lean companion](lean/)

The [working paper](alternating-diameter.pdf) gives a proposed bound of $C n^{4.59}$ for the undirected diameter of the alternating group on $n$ letters, uniformly over all generating sets. Each generator and its inverse costs one letter.

The [ten-page supplement](longer-tuples/study-twist66.pdf) lowers the proposed exponent to **4.585**. It changes the way a walk acts on a tuple in Lemma 5.2(ii). A long walk spreads the distribution even if a few letters have bad trajectories. A shorter walk controls small marginals, then a second long walk handles the high degrees. See [the new tables and reproducible checks](longer-tuples/) for the revised parameters and starting cases.

**Proof status.** The paper gives a mathematical argument. The full proof still needs independent review and an end-to-end formalization. The Lean companion proves selected lemmas. The Python checks verify the numerical inequalities under the reductions in the paper. The strongest complete Lean theorem linked here is [Adam Thomas’s exponent 6.22](https://github.com/seaneberhard/alternating-diameter-lean/blob/68f4ee8c7e0fc3012fe56fd63432316b473a3ac4/diameter/Six/Main.lean).

## A route through the paper

Page 1 gives a guide to the proof and page 3 explains the cost calculation. Part I seeks an element of order greater than $n$ close to the identity. If it finds one, short powers and conjugates supply the mixing estimates on ordered tuples. Part II rules out the remaining case. To read the group theory first, start with Proposition 17.1 and then read Part II.

| Step on the main route | Where to look | Contribution to the exponent, rounded up |
| --- | --- | ---: |
| Start from the short element and mix tuples of length about $n^{0.036}$ | [Section 13](paper/study-arithmetic57.tex) | 1.464875 |
| Accelerate the trace estimates and finish with the ordinary climb | [Section 14](paper/study-higharith60.tex) and [Section 4](paper/study-terminal28.tex) | 2.624625 |
| Pass from mean square displacement to diameter | [Section 4](paper/study-terminal28.tex) | 0.5 |
| **Total** | | **4.589500** |

The table reproduces the calculation in the original paper. In the supplement the second contribution drops to **2.619819**. The revised total, rounded up term by term, is

$
1.464875+2.619819+0.5=4.584694.
$

This leaves room below 4.585 for factors of size $n^{o(1)}$. Other cases have their own estimates. In particular, the preliminary bound used in Part II for smaller alternating groups is proved separately in Part I.

The new ingredient in version 60 appears in [Lemma 5.4](paper/study-core60.tex). A short walk succeeds from every point on a sufficiently large orbit. The [tuple construction](paper/study-leaf60.tex) can then fix all smaller orbits pointwise. When a conjugating word takes a further point into a small orbit, the inverse conjugator puts it back in place. Tracking this event separately in [Section 5.8](paper/study-routes60.tex) allows three repetitions to reduce its probability to its cube, up to the error terms there.

The paper builds on [Thomas’s short conjugates and short powers](https://github.com/seaneberhard/alternating-diameter-lean/blob/68f4ee8c7e0fc3012fe56fd63432316b473a3ac4/diameter/notes/short-conjugates.pdf), [Ao’s trace argument](https://hexagonmath.org/2612.09103v2), and [Bucić, He and Kučerák’s tuple estimates](https://hexagonmath.org/2612.04299v2). It uses the [growth theorem and the short subnormal series criterion](https://github.com/seaneberhard/finitary-gromov-lean/tree/0fe185dd6b61c26abff04993e661795bbb35a7a9) at exponent 3.999. The [bibliography](paper/study-refs42.tex) identifies the versions.

## Reproducing the checks

From this directory, use Python 3.11 or later with assertions enabled. All four programs use only the standard library.

```sh
(cd paper && python3 study-check60.py && python3 study-cost60.py)
(cd longer-tuples && python3 study-check66.py && python3 study-cost66.py)
```

For the 4.59 paper, the [first program](paper/study-check60.py) checks 1,948 local improvements, 76 routing codes and 1,643 trace intervals. The [second program](paper/study-cost60.py) checks the arithmetic in Part II. Keep the four CSV files in the same directory. The [recorded output](paper/numerical-checks.txt) gives the bounds for the different cases.

To rebuild the PDF with TeX Live and latexmk, run

```sh
(cd paper && latexmk -pdf -no-shell-escape study-draft60.tex)
```

The numbers in the input filenames record earlier revisions of the sections. The main PDF and tables are version 60. The longer-tuples supplement and its new tables are version 66. The [Lean companion](lean/) is version 61 and includes a stronger form of the involution estimate in Lemma 7.4. This improvement leaves the final exponent unchanged.
