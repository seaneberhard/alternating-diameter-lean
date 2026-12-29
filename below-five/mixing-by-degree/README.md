# Mixing a tuple one range of degrees at a time

This [twelve-page supplement](study-twist71.pdf) proposes an exponent of **4.582** for the undirected diameter of the alternating groups. Read it alongside the [4.59 working paper at commit 91a2e5c](https://github.com/seaneberhard/alternating-diameter-lean/blob/91a2e5c56263928a711e30358dfead01867fefa7/below-five/alternating-diameter.pdf).

Sections 1–9 change the leaf construction in Lemma 5.2(ii). A walk can fail on many individual letters of a tuple. Discarding just the words with too many failures gives an entry bound for each of several tuple lengths. On the product space we separate functions according to which coordinates have mean zero. The diagonal blocks give a contraction at the appropriate lengths. Inclusion and exclusion on the defective slots controls the error in taking only these diagonal blocks. Sections 10–11 give the numerical choices and the starting cases. The source is [study-twist71.tex](study-twist71.tex).

This note supersedes the [earlier 4.585 supplement](https://github.com/seaneberhard/alternating-diameter-lean/blob/75647f76323e7dbd53fb47ee601456f8b6ed82a2/below-five/longer-tuples/study-twist66.pdf). The earlier supplement is not a prerequisite.

The argument uses the remaining results of the working paper, including the centred collision estimate in Section 5.5 with the range discussed on page 4 of the supplement. **This is a proposed mathematical proof. The complete diameter argument is not certified in Lean.**

## Reproducing the arithmetic

Use Python 3.11 or later with assertions enabled. No third-party packages are needed.

```sh
python3 study-check71.py
python3 study-cost71.py
```

The first script checks 1,948 promotions, 79 routing codes, 1,708 trace intervals, and the initial and auxiliary cases. It uses integer intervals with outward rounding. The second checks the arithmetic in Part II using the earlier, more conservative rounded trace bounds where sufficient. It uses integers and high-precision decimal arithmetic. [Recorded output](study-audit71.txt) is included for comparison. These scripts check the specified numerical inequalities only. They do not verify the deductions that reduce the mathematical problem to those inequalities.

The four CSV files are the input witnesses. The two files with suffix 57 are unchanged from the 4.59 paper. Files with suffix 71 contain the new choices.

