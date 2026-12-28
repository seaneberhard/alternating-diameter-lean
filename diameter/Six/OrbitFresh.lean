import Six.OrbitFollow
import Six.OrbitTail
import Six.NestWords

/-! Assemble the fresh letters for an arbitrary signed-walk tree, from
estimates on uniform conjugating permutations. Paper.tex lines 938–977. -/

noncomputable section
open Real Finset Equiv Babai.Alt Diameter250 Classical Vtlean.NonVN
open Six.OrbitExactTree Six.OrbitBudget Six.OrbitFreshPath

namespace Six.OrbitFresh

variable {n k : ℕ}

def Tests (n : ℕ) : Prop :=
  ∀ a : A n, (n:ℝ)^(0.5054:ℝ) ≤ ((fixed a).card:ℝ) →
    ((fixed (a ^ 2)).card:ℝ) < (n:ℝ)^(0.804:ℝ) →
    ∀ k, start n ≤ k → k ≤ size n 0.05295 →
      OrbitTail.Uniform a.val (turns k)

lemma room (hn : Tall n) (hk : start n ≤ k) (hk' : k ≤ size n 0.05295) :
    required n k + 2 ≤ n := by
  have u := smaller hn hk
  have v := (magnitude (u:=0.05295) hn (by norm_num) (by norm_num)).2.1
  have := hn.start_low
  omega

theorem candidates (hn : Tall n) (work : Tests n) (a : A n)
    (hf : (n:ℝ)^(0.5054:ℝ) ≤ ((fixed a).card:ℝ))
    (hs : ((fixed (a ^ 2)).card:ℝ) < (n:ℝ)^(0.804:ℝ))
    (hk : start n ≤ k) (hk' : k ≤ size n 0.05295) :
    NestExact.Candidates a k (turns k) := by
  have cont := work a hf hs k hk hk'
  have est := OrbitFollow.estimates hn a hf hs hk hk'
  intro B μ mix
  have pop : (n:ℝ)^(0.5054:ℝ) ≤ NestSquare.fixed a.val := by rwa [NestWords.fixed_val]
  have M := OrbitRoots.moments hn μ (room hn hk hk') mix pop est
    (fun _ hj => OrbitRoots.room hn hj.le)
  have C := OrbitTail.counts hn μ (room hn hk hk') mix cont
  exact ⟨Z a.val, fun g _ j _ x hx => valid _ _ _ _ hx,
    fun j hj => (M j hj).1, fun j hj => (M j hj).2, OrbitContinuation.conditional hn C⟩

end Six.OrbitFresh
