# A larger tuple in the fixed-letter argument

This [ten-page supplement](study-twist66.pdf) proposes an exponent of **4.585** for the undirected diameter of the alternating groups. Read it alongside the [4.59 working paper at commit 91a2e5c](https://github.com/seaneberhard/alternating-diameter-lean/blob/91a2e5c56263928a711e30358dfead01867fefa7/below-five/alternating-diameter.pdf).

Sections 1–7 change the leaf construction in Lemma 5.2(ii). A long walk spreads the distribution while allowing a small number of bad trajectories. A shorter walk controls the low-degree marginals. Averaging over placements in a larger tuple suppresses the high degrees. Sections 8–9 give the changes to the numerical choices and to the starting cases. The source is [study-twist66.tex](study-twist66.tex).

The argument uses the remaining results of the working paper, including the centred collision estimate in Section 5.5 with the range discussed on page 2 of the supplement. **This is a proposed mathematical proof. The complete diameter argument is not certified in Lean.**

## Reproducing the arithmetic

Use Python 3.11 or later with assertions enabled. No third-party packages are needed.

```sh
python3 study-check66.py
python3 study-cost66.py
```

The first script checks 1,948 promotions, 78 routing codes, 1,681 trace intervals, and the initial and auxiliary cases. It uses integer intervals with outward rounding. The second checks the arithmetic in Part II using the earlier, more conservative rounded trace bounds where sufficient. It uses integers and high-precision decimal arithmetic. [Recorded output](study-audit66.txt) is included for comparison. These scripts check the specified numerical inequalities only. They do not verify the deductions that reduce the mathematical problem to those inequalities.

The four CSV files are the input witnesses. The two files with suffix 57 are unchanged from the 4.59 paper. Files with suffix 66 contain the new choices.

