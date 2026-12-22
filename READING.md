# How short words move long tuples in the alternating groups

This private Lean extension accompanies the 40-page reading draft of 22 December 2026, 13:16. All page numbers refer to short-words-redraft.pdf and all TeX lines to the matching source. The paragraph on Lean is on page 40, line 1493. The guide uses the printed numbers. File and declaration names retain their earlier spelling so that existing imports and calls still work.

The paper credits Adam Thomas with the strategy and central arguments and Sean Eberhard with simplifications, the elementary opening and a Lean proof of the theorem. Eberhard’s proof is in Radius/Alt.lean. This extension is a separate formalisation of the reading draft in the same project. The page 40 account of the growth estimate credits the covariance and commutator estimates to Eberhard and Manners and the determinant argument to Thomas.

## Start with the induction

Read Reduction/ReadRedraft.lean for Theorem 1 and Corollary 2 on page 1, TeX lines 25–35. The theorem Babai.Alt.Reading.Redraft.short_words gives a single natural exponent C. For every n ≥ 5 and every generating set, each element has a list of generators and inverses of length at most n^C in the alternating group and 3 n^C + 1 in the symmetric group. No growth or mixing assertion appears among its hypotheses.

The key file is Reduction/ReadPlainInduction.lean. Its proposition5_1 holds for any permutation generators whose group acts transitively on ordered tuples of b = 10⁹ distinct letters and whose ball satisfies the stated volume bound. This is the choice of induction hypothesis that makes the proof short. A permutation such as (12)(34) restricts to the odd permutation (12) on {1,2}. The inductive statement applies to that kind of restriction without changing generators.

1. Begin at K = ⌈10²⁶ log n⌉. As long as the ball gains enough volume, increase the number of letters that can be prescribed.
2. A failure before the cycle prescription becomes available produces an involution with about √n fixed letters. Its centraliser supplies a smaller orbit. The action on it meets the same b-transitivity and volume requirements with the same coefficient A₀.
3. Apply the inductive hypothesis once at radius one on the orbit of size m. Each restricted generator lifts at cost 4r. The word obtained on the orbit has order greater than n², so its lift has order greater than n² as well. The total cost for this part is at most 4rm^B.
4. This word guarantees the remaining gains. Since m ≤ n^0.51, one exponent B absorbs the other costs. Lean takes B = 10³⁸ for this proposition. The exponent is chosen for the polynomial radius bound in this proposition alone.

ReadPlainLift contains the lift and the inequality for the total cost. ReadPlainStart applies the proposition to generators of Aₙ. At that point ReadPlainTransfer regards each generator as the very same permutation in Sₙ. All balls and tuple probabilities are unchanged. Two separate uses of parity remain legitimate. A ball containing Aₙ gives a uniform tuple law, and the passage from Theorem 1 to Corollary 2 uses the two sign classes.

## Where the arguments agree and where they differ

All filenames below are relative to Reduction. The theorem names are relative to Babai.Alt.Reading unless qualified. The comparisons concern mathematical arguments. Lean also needs explicit finite thresholds, exceptional cases and estimates for rounded integers.

### §§1–2. Growth and transport

ReadInsertAssembly follows the product kE(r) up to either exit. The gain is 1 + 10⁻¹⁴ and the radius multiplier is 2,000,000. The paper’s explanation of why this gives polynomial total cost is the more readable one. Lean bounds the product by n³ before the exit and arranges one common enlargement for either exit. DirectSymmetric takes care of odd elements in the corollary.

On page 3, the proof of Proposition 2.1 invokes Eberhard’s simple_scale_step from Radius/Small.lean at TeX line 107. In ReadPlainStart, Plain.proposition2_1_sean derives the statement from Babai.simple_proper in Radius/Induction.lean. The main proof calls Babai.simple_growth. ReadPlainTranscript proves the general signed and nonnegative versions of Lemma 2.2 for adaptive forward and inverse questions. The paper’s transcript argument is concise. The applications use more specialised query bounds. ReadSmallFinish proves the small-support conclusion for arbitrary permutation generators. ReadConvert uses translated averages and halves the error. ReadMixedSmooth, ReadMixedTransport and ReadMixedCheap give Lemmas 2.5–2.7. The paper’s Bernoulli calculation is easier to follow. In the last conversion Lean can afford to use n³ trials.

### §§3–4. The logarithmic opening

Plain.AllLog.proposition_3_1 works for every C ≥ 1. The main proof uses the specialisation Plain.AllLog.first_transitive of the same argument. Plain.LogRun.proposition_3_2 gives transport at 6Dr or containment of Aₙ at n²¹r. The iteration uses its transport lemma after checking small support once in the original reserve ball. ReadPlainStep uses the sparse relation argument up to the fixed logarithmic target. For a larger target, the volume already pays for fixing twice the number of target letters, so Lemma 2.6 suffices. ReadPlainLogRun uses the decreasing quantity 10⁹(K − k + L/k + L) to pay for the steps. The two ranges in the paper are easier to motivate.

ReadPlainPins gives a useful simplification. If no two distinct letters outside W are joined by the pinned word g, its support lies in W ∪ g⁻¹W. This has size at most n/5, contradicting support greater than n/4. No invariance of W is needed for this particular deduction. ReadPlainAmplify and ReadPlainPinned account for the extra pins in Lemma 3.5 on page 9, lines 319–328. ReadPlainWitness, ReadPlainSlice, ReadPlainTrim and ReadPlainDistance give the first concentrated level, pruning and transport. Finite sums implement the two tail estimates written as integrals.

In Lemma 4.2 on pages 12–13, lines 439–461, the two-place estimate is on page 12, line 454. ReadPlainMatrix uses only the selected prefix and the opposite coordinates. It proves the 0.99 lower bound before relaxing it to 0.9. ReadPlainClosure and ReadPlainGridRun count the new pins and the columns. In ReadPlainRowTest the fourth moment follows by marking one hit, then bounding the other three factors. Exposing both columns first covers coincident columns as well. The 0.8z signal, fourth moment at most one and second moment at most four all hold.

### §5. One involution and one smaller orbit

The paper proves Lemma 5.4 here and first uses it in Lemma 8.5 on page 29. The five displays (5.3)–(5.7) start at TeX lines 582, 593, 616, 643 and 676 respectively.

| Paper | Pages | TeX lines | Lean proof |
| --- | --- | --- | --- |
| Lemma 5.4. Common multiples | 15–16 | 573–606 | ReadPrimeBlocks proves (5.3) and (5.4) as initialLCM_le and primeIndex_le. In ReadLengths, LengthCover.size counts the moduli and LengthCover.cover supplies a multiple for each length. |
| Lemma 5.5. Copies and centralisers | 16–17 | 611–625 | Plain.copyBounds in ReadPlainCentral gives (5.5). |
| Lemma 5.6. Large order | 17 | 629–636 | Plain.highOrderGainPowers in ReadPlainCentral gives the gain or a word of small support. |
| Lemma 5.7. Fixed letters | 17–18 | 641–657 | Plain.involutionSquareRoot in ReadPlainSquareRoot gives the bounds in (5.6). |
| Lemma 5.8. Smaller orbit | 18 | 662–688 | ReadPlainSuborbit uses the counting argument of (5.7). Plain.Suborbit.extract_suborbit supplies the restricted generators. |

ReadPlainSeed, ReadPlainTurn, ReadPlainAdvance and ReadPlainGain give the two advances and the involution. ReadPlainCentral, ReadPlainCopies, ReadPlainCompleteCopies and ReadPlainSquareRoot count commuting words. ReadPlainSuborbit proves a slightly stronger assertion about the restricted generators. After any fewer than b pins, every nonempty subset of at most half the remaining orbit can be left by one generator fixing the pins. This implies the required transitivity. The smallest-orbit explanation in the paper is shorter. The extra log 2 in the volume inequality can be dropped. The proof retains the available K-law when it obtains the large-order word, avoiding a separate comparison between rounded thresholds.

### §6. Many fixed letters

ReadFullCommon proves the general independent-law version of Lemma 6.1. Bounding the second moment about the reference mean directly avoids a separate estimate of the true mean in the final probability calculation. The main argument uses an identical-law special case. ReadReduced, ReadConjugates, ReadFresh, ReadGiant, ReadPairOrbit, ReadConjugator, ReadLadder, ReadRouting and ReadMiddle yield the fixed-set exit. Some conjugators are inverted. Swapping the source and target of a prescribed arrow proves the inverse-law assertion with no symmetry assumption. The printed orientation is easier to follow. Lean sometimes needs only positive probability where the paper estimates a probability tending to one.

### §7. Many short words

ReadFullVolume gives Proposition 7.1 with the printed parameters for 0 < δ < 1. ReadTop checks the top-list argument. The main proof also uses posterior lists and an entropy estimate. ReadRatio needs one common good test set, which a first moment supplies. ReadVotes and ReadDecode prove recovery by counting and injectivity. ReadSplitPaths and ReadPathMoments sum the joint event of survival and no renewed meeting. ReadOrbitCount and ReadVolumeGain give a shorter ending to the count. Bound the number of codes by the marker cost times the pointwise stabiliser count to the power 2ν. Taking logarithms avoids singling out a productive coordinate.

### §8. How many images can lie in one cycle class?

| Paper | Pages | TeX lines | Lean proof |
| --- | --- | --- | --- |
| Lemma 8.5. Short cycles | 29 | 1065–1074 | At line 1069 the paper applies Lemma 5.4 with N = τ. ReadLengths applies the cover in short_lengths. |
| Lemma 8.6. Colour classes | 29 | 1081–1086 | ReadPieces gives sameColour_bound and colour_squares. |
| Lemma 8.7. Recovery of a, b and the conjugate | 30–31 | 1088–1132 | FullPieces.lemma8_8 and FullPieces.lemma8_8_windows in ReadFullPieces. |
| Lemma 8.8. Bound on the size of A | 31 | 1134–1145 | FullPieces.lemma8_9 in ReadFullPieces gives the bound 2 exp(Δ). |

ReadImages uses the fixed-image count in Laws. For each image y fix a representative σ(y). Given b and y, put t = σ(bT) and z = σ(y)t⁻¹b. The code tz⁻¹cz recovers t from its action on T. Within one fibre, comparison with a fixed z₀ recovers z from zz₀⁻¹, then y and b. This avoids selecting a largest fibre. Lemmas 8.5 and 8.6 apply the common-multiples bound and control the colour classes respectively. The paper’s grouping of the largest classes is simpler.

For Lemma 8.7 on pages 30–31, FullPieces.lemma8_8 invokes FullPieces.lemma8_8_windows in ReadFullPieces. The construction FullPieces.consecutive_windows starts a window of τ letters at every letter of a long cycle. Each window predicts only the image of its starting letter. Summing the failure probabilities counts the expected number of mistakes without any independence assumption. Markov’s inequality gives the required control. Both recoveries use these windows. In the second test the proof uses the true value of b and then adds the two failure probabilities, as explained at line 1131. This avoids conditioning on success of the first test. The success bound remains 1 − 68/log n at the threshold 50 log n. ReadWrong uses the weaker upper bound 2τ for window length, while the paper uses τ. Check38.lean requires the window argument in the final theorem and excludes choosePieces and split_pieces. FullPieces.lemma8_9 gives the printed bound in Lemma 8.8. The proof of Proposition 8.1 uses FullPieces.thin directly at 2r inside the 36r separation budget. The main theorem needs only the bound at r.

### §9. Predicting inverse images

ReadInsertBase, ReadInsertUniform and ReadInsertMiss use an actual uniformly random insertion, repetitions allowed, with shifts 1 through n⁴. ReadInsertTrue, ReadInsertPairs, ReadInsertOften and ReadInsertDecode use the three tests and deletion. ReadInsertPrice and ReadInsertUpgrade multiply the two single-record counts with one common denominator. This is the six-test estimate in the paper. For the wrong guesses one may count directly over one full joint period, then bound the last incomplete block by another full period. ReadInsertForecast assembles the estimates at the parameter values needed by §11.

### §10. The fourth moment

Page 36, line 1329, explains the obstacle. The prefix and the four suffix tuples together can involve more than k letters. The paper subtracts the uniform average before squaring. ReadPlainSigned eliminates singleton letters using harmonicity. In ReadPlainHolder, at each remaining letter choose two factors containing it. Apply Cauchy–Schwarz to those two and bound the others by their square norms. This is the two-factor form of the paper’s Hölder argument and avoids the earlier entropy proof. ReadArrowSigned, ReadArrowUniform, ReadArrowPair and ReadArrowConditional give the signed factorial estimate and the conditional bound. An exact law through 2k suffices, so the comparison uses the uniform law on Aₙ.

ReadKernelLaw and ReadPlainJoint construct one probability distribution on the marked sets before the prefix and both permutations are chosen. ReadPlainLow and ReadPlainTensor keep the relative error when summing the fourth power. Its cost is ε, with no factor n^(4q). ReadPlainTail bounds the large sets by 3(p/n)^(k−4q). Plain.difference_bound in ReadPlainDifference keeps the actual mass α²θ until the numerical step. After division by α² the resulting bound is

    θ (14ε + 6(p/n)^(k−4q)).

ReadArrowMoment proves the final n^(−0.003q) bound with trace bound n^(−0.008q). The check follows the main theorem through these proofs.

### §11. The longer tuple

ReadInsertLower proves the prefix probability bound 2⁻ᵖα/16. ReadArrowPosterior averages with the law of the two records before conditioning. ReadBessel and ReadGain use a quadratic maximisation identity in place of constructing conditional means. The paper’s conditional means and eigenvector explanation are easier for readers. ReadPower and ReadInsertStep preserve the actual costs and the new level ⌊51k/50⌋ throughout k₀ ≤ k ≤ n^(1/1,000,000). The large-degree estimate uses log n ≥ 10²⁰. The final theorem covers all n ≥ 5 by increasing C.

## Verification and replay

This extension uses Sean Eberhard’s alternating-diameter-lean at 599bddd849675ca83063bdda63bdf94772f4e11e with Lean 4.34.0-rc1 and mathlib 816148f1982f1eabba85ded760e695847e1d3812. This branch adds 226 Lean modules, Check38.lean, the recorded inspection, the guide and replay files. The manuscript and its review history remain in the private archive. The pinned repository and its ordinary dependencies supply the remaining imports.

The 40-page revision preserves all 58 numbered results and all 31 numbered equations of the preceding reading draft. We compared their TeX by label, ignoring whitespace. The Lean changes affect comments and a checker message only. We reran Check38.lean against the previously compiled proofs. The sole change in its output is the printed number of Lemma 8.7. The final inspection checked all 2,514 theorem declarations in the 164 reading modules, including private proofs. The only allowed axioms are propext, Classical.choice and Quot.sound. The final word theorem reaches 150 of these modules. The checker requires 209 declarations and excludes 130 alternatives from its dependency graph. It separately traces Proposition 5.1 and the fourth moment, and rejects the old parity reduction. Some general statements, including the general adaptive transcript bound, are verified independently of the special cases used in the main proof. This checks the Lean mathematics. The comparison with the prose was a human-readable source review.

To inspect the exact theorem, the checked dependencies and the axiom reports, see theorems38.txt. To replay, use a clean checkout of this commit with the pinned base in its history and the usual Lean dependencies. Run the following commands from its root.

    python replay38.py --check-files
    python replay38.py --check-project
    python replay38.py

The first command checks the extension files and import list. The second also verifies that the checkout is clean and that the only changes to the pinned base are the listed additions. The third builds prerequisites with Lake, compiles the reading modules in dependency order and runs the inspection. Once compiled, the inspection alone can be repeated with the following command.

    lake env lean Check38.lean
