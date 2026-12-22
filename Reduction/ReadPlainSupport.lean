import Reduction.ReadPlain

/-! Small support in the opening induction, for a marking by arbitrary
permutations. The shrinking commutators and their conjugators are words
in this very marking. Once the ball contains every even permutation,
their uniform distribution supplies the desired tuple law. -/

noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt.Reading.Plain

/-- The triple law suffices for every target leaving two letters unused.
No generation hypothesis or parity hypothesis on the short word is needed. -/
theorem small_level {n k : ℕ} {T : Finset (Perms n)} {u : Perms n} {r : ℝ}
    (hn : 10000 ≤ n) (hr : 0 ≤ r) (lev : Level T r 3)
    (hu : u ∈ ball T r) (hne : u ≠ 1) (hs : 4*(moved u).card ≤ n)
    (hk : k+2 ≤ n) : Level T ((n:ℝ)^21*r) k := by
  obtain ⟨_,μ,mix⟩ := lev
  have cover := Reading.small_finish hn hr μ mix hu hne hs
  exact ⟨hk, MixedCheap.of_even hk cover⟩

/-- The small-support exit at the radius budget used in the opening. -/
theorem boot_small {n : ℕ} {S : Finset (Perms n)} {r : ℝ}
    (hn : Large n) {g : Perms n} (hr : 1 ≤ r) (hl : Level S r 3)
    (hw : g ∈ ball S r) (hne : g ≠ 1) (hc : 4*(moved g).card ≤ n) :
    Level S ((n:ℝ)^32*r) (start n) := by
  have hr0 := zero_le_one.trans hr
  have law := small_level hn.size hr0 hl hw hne hc (hn.room le_rfl)
  exact law.radius (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hn.one.le (by decide : 21 ≤ (32:ℕ))) hr0)

#print axioms small_level
#print axioms boot_small

end Babai.Alt.Reading.Plain
end

