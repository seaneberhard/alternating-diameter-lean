import Improved.SquareBudget

/-!
# How many squaring steps are needed
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}
variable {K M : ℝ}
namespace Kit
variable (D : Kit S r a s K b) {w : Trial n}


def seed (K : ℝ) := ⌈reserve K * 2^8⌉₊

include D

lemma fees : 0 ≤ b :=
  le_trans (by positivity) D.cost

lemma climb (hn : (seed K:ℝ) ≤ n) (hs : 16 ≤ s) (j : ℕ) :
    ∃ T : Finset (Fin n), ∃ M : ℝ,
      (T.card:ℝ) ≤ seed K + (j:ℝ)*(2*b) ∧
      1 ≤ M ∧ M^4 ≤ s ∧ reserve K * M^8 ≤ ((limited S (10*r) T M).card:ℝ) ∧
      (s ≤ 100*((limited S (10*r) T M).card:ℝ) ∨ (2:ℝ)^(2^j:ℕ) ≤ M) := by
  induction j with
  | zero =>
    obtain ⟨T,_,ct⟩ := exists_subset_card_eq (s:=(univ:Finset (Fin n)))
      (show seed K ≤ #univ by simpa using (Nat.cast_le (α:=ℝ)).mp hn)
    have sub : T ⊆ limited S (10*r) T 2 := fun _ hx =>
      in_limited.mpr ((in_limited.mp (pin_limited S (10*r) T hx)).trans (by norm_num))
    refine ⟨T,2,by simp [ct],by norm_num,by norm_num;exact hs,?_,Or.inr (by norm_num)⟩
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (ct.ge.trans (card_le_card sub)))
  | succ j ih =>
    obtain ⟨T,M,f,hm,ms,hc,g⟩ := ih
    have bf := D.fees
    push_cast
    by_cases z : s ≤ 100*((limited S (10*r) T M).card:ℝ)
    · exact ⟨T,M,by linarith only [bf,f],hm,ms,hc,Or.inl z⟩
    have ms' : (largeCost K * M^2)^4 ≤ s := (list_price D.one (M:=M)).trans
      (hc.trans (by linarith only [not_le.mp z,Nat.cast_nonneg (α:=ℝ) (limited S (10*r) T M).card]))
    have c := le_mul_of_one_le_right (show 0 ≤ reserve K by linarith only [reserve_big D.one])
      (one_le_pow₀ (n:=8) hm)
    have h3 : 3 ≤ (limited S (10*r) T M).card := by
      exact_mod_cast (show (3:ℝ) ≤ (limited S (10*r) T M).card by
        linarith only [reserve_big D.one,c,hc])
    obtain ⟨P,p,q⟩ := D.square T (zero_lt_one.trans_le hm) h3 (le_of_not_ge z)
    refine ⟨P,largeCost K * M^2,by linarith only [p,f],
      one_le_mul_of_one_le_of_one_le (large_ge D.one) (one_le_pow₀ hm),ms',
      (next_reserve D.one hc).trans q,Or.inr ?_⟩
    rw [pow_succ (2:ℕ),pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (g.resolve_left z) _).trans
      (le_mul_of_one_le_left (by positivity) (large_ge D.one))

lemma reach (hn : (seed K:ℝ) ≤ n) 
    (hs : 16 ≤ s) :
    ∃ T : Finset (Fin n), ∃ M : ℝ,
      (T.card:ℝ) ≤ seed K + (turns n:ℝ)*(2*b) ∧ 1 ≤ M ∧ M^4 ≤ s ∧
      s ≤ 100*((limited S (10*r) T M).card:ℝ) := by
  obtain ⟨T,M,f,d,c,hc,g⟩ := D.climb hn hs (turns n)
  refine ⟨T,M,f,d,c,g.resolve_right fun u => ?_⟩
  have p : 1 ≤ reserve K := by linarith only [reserve_big D.one]
  have h : M ≤ M^8 := le_self_pow₀ d (by decide)
  have m := ((h.trans (le_mul_of_one_le_left (by positivity) p)).trans hc).trans
    (Nat.cast_le.mpr (show #(limited S (10*r) T M) ≤ n by simpa using Finset.card_le_univ (limited S (10*r) T M)))
  exact (exhaust D.draw.tall).not_ge (u.trans m)

end Kit

end Diameter250.Initial.Duo
