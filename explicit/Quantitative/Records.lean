import Quantitative.Moments

/-!
# Identifying labels in the same record

An accepted label has total score at least 1.005 log n. The score comes
from weights max(1,n p). False matches have mean weight at most 13, and
the true score is large often enough unless the conditional entropy
is already large.
-/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Scores
open Classical Nest Cube Finish Tails
variable {n k d m t i j u a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

def cutoff (n : ℕ) := 201/200*log (n:ℝ)

def passes (ν : Law C) (x z : Fin n) (w : Inputs n m × ArrayG n m) :=
  cutoff n ≤ ∑ i, posteriorScore ν x z (w.1 i,w.2 i)

def pinpoint (ν : Law C) (T : Finset (Fin n)) (V : Inputs n m) (Y : ArrayG n m) (x : Fin n) :=
  x ∈ T ∨ (passes ν x x (V,Y) ∧ ∀ z ∉ T, passes ν x z (V,Y) → x = z)

def found (ν : Law C) (T : Finset (Fin n)) (w : Inputs n m × ArrayG n m) :=
  ∑ x, bit (pinpoint ν T w.1 w.2 x)

def testLevel (ε : ℝ) := 1-17/20*(115/100*ε)

section Recovery
variable (ht : (powersetCard t T).Nonempty) (hc : C.Nonempty)
include ht hc

lemma good_label (hn : Large n) (a : stable μ (Law.uniform hc) t T)
    (b : ¬control (Law.uniform hc) t (testLevel ε)) (hx : x ∉ T)
    (eps : 1/10^11 ≤ ε) (many : 438/100 ≤ (m:ℝ)*ε) :
    ((sample ht μ).batch hc m).prob (fun w => ¬ passes (Law.uniform hc) x x w) ≤ 1/9 := by
  let f := posteriorScore (Law.uniform hc) x x
  let ρ := (sample ht μ).batch hc m
  let ψ := (sample ht μ).independent (Law.uniform hc)
  have p : 0 < log (n:ℝ) := hn.plus
  have h : (n:ℝ)⁻¹ ≤ 1/10^15 := by
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [hn.log,Real.log_le_self hn.pos.le]
  have up : ψ.mean (fun w => exp (targetRate n*f w)) ≤ exp (-966/1000*ε) := by
    apply le_trans (a.true_bound ht b hx)
    unfold testLevel
    linarith only [h,eps,Real.add_one_le_exp (-966/1000*ε)]
  have e : targetRate n * cutoff n = -201/100 := by
    unfold targetRate cutoff
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (exp_pos (targetRate n * cutoff n))
  apply le_trans (ρ.markov (f:=fun w => exp (targetRate n * ∑ i, f (w.1 i,w.2 i)))
    (fun _ _ => (exp_pos _).le) ?_)
  · rw [show ρ.mean _ = _ from (sample ht μ).batch_exp (m:=m) hc f (targetRate n),e]
    apply le_trans (pow_le_pow_left₀ (ψ.lower _ _ (fun _ _ => (exp_pos _).le)) up m)
    rw [←exp_nat_mul,←div_eq_mul_one_div,le_div_iff₀ (by norm_num : (0:ℝ) < 9)]
    have low : (9:ℝ) ≤ exp (221/100) := by
      have := exp_one_way 9 221 (by norm_num)
      push_cast at this
      exact this
    apply le_trans (mul_le_mul_of_nonneg_left low (exp_pos _).le)
    rw [←exp_add,exp_le_exp]
    linarith only [many]
  intro w _ miss
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (not_le.mp miss).le
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) p.le)

lemma bad_label (hn : Large n) (a : stable μ (Law.uniform hc) t T)
    (u : (n:ℝ)/6 ≤ (n:ℝ)-t-1) (hx : x ∉ T) (hz : z ∉ T) (e : x ≠ z)
    (few : (m:ℝ) ≤ 5*10^11) :
    ((sample ht μ).batch hc m).prob (passes (Law.uniform hc) x z) ≤ 1/(100*n:ℝ) := by
  let f := posteriorScore (Law.uniform hc) x z
  let ρ := (sample ht μ).batch hc m
  let ψ := (sample ht μ).independent (Law.uniform hc)
  have h : 0 < (n:ℝ) := hn.pos
  apply le_of_mul_le_mul_left _ (exp_pos (1 * cutoff n))
  apply le_trans (ρ.markov (f:=fun w => exp (1 * ∑ i, f (w.1 i,w.2 i)))
    (fun _ _ => (exp_pos _).le) (fun w _ hit =>
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hit zero_le_one)))
  rw [show ρ.mean _ = _ from (sample ht μ).batch_exp (m:=m) hc f 1,one_mul]
  apply le_trans (pow_le_pow_left₀ (ψ.lower _ _ (fun _ _ => (exp_pos _).le))
    (a.false_bound hn ht u hx hz e) m)
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_exp,log_div (by positivity) (by positivity),log_one,log_mul (by positivity) h.ne',cutoff]
  linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)) (Nat.cast_nonneg (α:=ℝ) m),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100),few,hn.log]

lemma one_correct (hn : Large n) (a : stable μ (Law.uniform hc) t T)
    (b : ¬control (Law.uniform hc) t (testLevel ε)) (u : (n:ℝ)/6 ≤ (n:ℝ)-t-1)
    (eps : 1/10^11 ≤ ε) (many : 438/100 ≤ (m:ℝ)*ε) (few : (m:ℝ) ≤ 5*10^11) (x : Fin n) :
    878/1000 ≤ ((sample ht μ).batch hc m).prob
      (fun w => pinpoint (Law.uniform hc) T w.1 w.2 x) := by
  let ρ := (sample ht μ).batch hc m
  let pass (z : Fin n) := passes (m:=m) (Law.uniform hc) x z
  by_cases hx : x ∈ T
  · exact ρ.lower _ _ (fun w _ => by simp [pinpoint,hx];norm_num)
  have d : ρ.prob (fun w => ¬pass x w) ≤ 1/9 :=
    good_label ht hc hn a b hx eps many
  let Bad := fun w => ∃ z ∉ T, x ≠ z ∧ pass z w
  have f : ρ.prob Bad ≤ 1/100 := by
    have no : (n:ℝ)*(1/(100*n:ℝ)) ≤ 1/100 := by
      have := hn.pos
      field_simp
      exact le_rfl
    conv at no => lhs;lhs;rw [←Fintype.card_fin n,←card_univ]
    refine le_trans (ρ.union_bound univ (fun z w => z ∉ T ∧ x ≠ z ∧ pass z w) ?_ ?_) no
    · rintro w _ ⟨z,hz,e⟩;exact ⟨z,mem_univ _,hz,e⟩
    intro z _
    by_cases k : z ∉ T ∧ x ≠ z
    · apply le_trans _ (bad_label ht hc hn a u hx k.1 k.2 few)
      exact ρ.prob_mono (fun _ _ e => e.2.2)
    apply ρ.cap
    intro w _
    rw [bit_no (fun v => k ⟨v.1,v.2.1⟩)]
    positivity
  have w : ρ.prob (fun y => ¬pinpoint (Law.uniform hc) T y.1 y.2 x) ≤ 1/9+1/100 := by
    refine le_trans (ρ.split_le ?_) (add_le_add d f)
    intro y _ fail
    by_cases h : pass x y
    · right
      by_contra bad
      exact fail (Or.inr ⟨h,fun z hz he => of_not_not fun ne => bad ⟨z,hz,ne,he⟩⟩)
    exact Or.inl h
  rw [ρ.complement] at w
  linarith only [w]

lemma all_correct (hn : Large n) (a : stable μ (Law.uniform hc) t T)
    (b : ¬control (Law.uniform hc) t (testLevel ε)) (u : (n:ℝ)/6 ≤ (n:ℝ)-t-1)
    (eps : 1/10^11 ≤ ε) (many : 438/100 ≤ (m:ℝ)*ε) (few : (m:ℝ) ≤ 5*10^11) :
    n*(878/1000) ≤ ((sample ht μ).batch hc m).mean (found (Law.uniform hc) T) := by
  have l := sum_le_sum (s:=univ) (fun x _ => one_correct ht hc hn a b u eps many few x)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at l
  unfold found
  rw [((sample ht μ).batch hc m).linear_sum univ (fun x w => bit (pinpoint (Law.uniform hc) T w.1 w.2 x))]
  exact l


end Recovery
section Cell
variable {V : Inputs n (m+1)} {Y Z : ArrayG n (m+1)}

lemma same_entry (same : record T V Y = record T V Z)
    (hV : V ∈ pool (powersetCard t T ×ˢ B) (m+1)) (a : pinpoint ν T V Y x)
    (b : pinpoint ν T V Z x) :
    x ∈ fixed (transfer (perm V) Y Z) := by
  rw [mem_fixed]
  by_cases hx : x ∈ T
  · exact agree same hx
  have z : (transfer (perm V) Y Z).val x ∉ T := by
    intro u
    exact hx (((transfer (perm V) Y Z).val.injective (agree same u)) ▸ u)
  symm
  apply (b.resolve_left hx).2 _ z
  unfold passes
  refine le_trans (a.resolve_left hx).1 (le_of_eq (sum_congr rfl ?_))
  intro i _
  have f : viewAt (rename (V i).2.val (V i).1) (Z i) =
      viewAt (rename (V i).2.val (V i).1) (Y i) := by
    rw [Law.seen_eq]
    intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
    have a := relay same i w
    rw [agree same ((mem_powersetCard.mp (mem_product.mp (pool_mem.mp hV i)).1).1 hw)] at a
    exact a
  simp only [posteriorScore,value,f,atLabel,relay same]

lemma pack (a : Far S r) (hr : 0 ≤ r) (hn : 16 ≤ n)
    (hV : V ∈ pool (powersetCard t T ×ˢ ball S r) (m+1)) (ν : Law C) :
    ∑ Y ∈ pool (ball S r) (m+1), found ν T (V,Y) ≤
      (pool (ball S r) (m+1)).card * (87/100*n) + (rect S r T m).card*(n:ℝ)^2 := by
  have f : 1 ≤ 87/100*(n:ℝ) := by linarith only [show 16 ≤ (n:ℝ) by exact_mod_cast hn]
  refine pack_records (P:=fun Y x => pinpoint ν T V Y x) (record T V)
    (a:=3/4*n) (fun _ hy => mem_product.mpr ⟨key_short hr (Subset.refl _)
      (perm_mem hV) hy,mem_univ _⟩) (by positivity) f (by nlinarith [sq_nonneg (n:ℝ)]) ?_
  intro Y hy Z hz same ne
  rw [bit_sum]
  refine le_trans ?_ (a.few (transfer_short hr (Subset.refl _) (perm_mem hV) hy hz)
    (transfer_ne (congrArg Prod.fst same) ne))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨u,w⟩ := (mem_filter.mp hx).2
  exact same_entry same hV u w

lemma upper (a : Far S r) (hr : 0 ≤ r) (hn : 16 ≤ n)
    (ht : (powersetCard t T).Nonempty) (μ : Law (ball S r))
    (hc : (ball S r).Nonempty)
    (price : (rect S r T m).card * (n:ℝ)^2 ≤ ((ball S r).card:ℝ)^(m+1)) :
    ((sample ht μ).batch hc (m+1)).mean (found (Law.uniform hc) T) ≤ 87/100*n+1 := by
  apply ((sample ht μ).iid (m+1)).cap
  intro V hv
  change ((pool (ball S r) (m+1)).card:ℝ)⁻¹ *
    ∑ Y ∈ pool (ball S r) (m+1), found (Law.uniform hc) T (V,Y) ≤ _
  apply (inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (pool_ready hc (m+1))))).mpr
  rw [mul_add,mul_one]
  exact (pack a hr hn hv _).trans (add_le_add_right
    (by rwa [pool_card,Nat.cast_pow]) _)


end Cell

end Babai.Alt.Scores
end
