import Improved.RowTrial

/-!
# A single deficit controls the separation after growth

Grow U by taking all in-neighbours, optionally retaining U. The same
operation on U ∪ V covers all possibilities. Subtract the trivial upper
bound on the part coming from V. Only the first two moments of a row
count are needed, so at most three letters are queried.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

lemma often (μ : Babai.Law B) {f : A n → ℝ} (p : 0 < a)
    (z : ∀ v ∈ B, 0 ≤ f v) (u : 2*μ.mean f ≤ a) :
    gain ≤ μ.prob (fun v => f v ≤ a) := by
  have l := μ.markov (P:=fun v => ¬ f v ≤ a) z
    (fun _ _ h => (lt_of_not_ge h).le)
  rw [μ.complement] at l
  have lo : gain ≤ 1/2 := by
    unfold gain
    exact (inv_anti₀ (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ Q^8 by
        apply le_trans _ (pow_le_pow_right₀ Q_one (by decide : (1:ℕ) ≤ 8))
        rw [pow_one]
        linarith only [Q_large])).trans (by norm_num)
  exact lo.trans (le_of_mul_le_mul_left (by linarith only [u,l]) p)

def amount (keep : Bool) (d : ℕ) : ℝ := if keep then (d:ℝ)+1 else d

lemma amount_ge (keep : Bool) (d : ℕ) : (d:ℝ) ≤ amount keep d := by
  cases keep <;> simp [amount]

def spread (keep : Bool) (G : Arcs n) (W : Finset (Fin n)) (σ : Sym n) :=
  if keep then W ∪ before G W σ else before G W σ

lemma spread_cap (keep : Bool) (b : Bounded H d) (W : Finset (Fin n)) (σ : Sym n) :
    ((spread keep H W σ).card:ℝ) ≤ W.card*amount keep d := by
  cases keep
  · simpa only [spread,amount,Bool.false_eq_true,ite_false,Nat.cast_mul] using
      Nat.cast_le (α:=ℝ) |>.mpr (before_cap b W σ)
  have u := (card_union_le W (before H W σ)).trans (Nat.add_le_add_left (before_cap b W σ) _)
  simp only [spread,amount,ite_true,mul_add,mul_one,add_comm ((W.card:ℝ)*d)]
  exact_mod_cast u

lemma united (sub : G ⊆ H) (keep : Bool) (U V : Finset (Fin n)) (σ : Sym n) :
    spread keep G (U ∪ V) σ ⊆ spread keep G U σ ∪ spread keep H V σ := by
  have q : before G (U ∪ V) σ ⊆ before G U σ ∪ before H V σ := by
    intro i hi
    obtain ⟨j,hj,m⟩ := before_iff.mp hi
    rcases mem_union.mp hj with h|h
    · exact mem_union_left _ (before_iff.mpr ⟨j,h,m⟩)
    exact mem_union_right _ (before_iff.mpr ⟨j,h,sub m⟩)
  cases keep
  · exact q
  intro i hi
  change i ∈ (U ∪ before G U σ) ∪ (V ∪ before H V σ)
  change i ∈ (U ∪ V) ∪ before G (U ∪ V) σ at hi
  rcases mem_union.mp hi with e|e
  · simp only [mem_union] at e ⊢
    tauto
  have a := q e
  simp only [mem_union] at a ⊢
  tauto

namespace Data
variable (c : Data S)

lemma new_size (W : Finset (Fin n)) :
    (1-5*fine n-5*expected W c.d)*(expected W c.d*n) ≤
      c.μ.mean (fun v => (#(before c.G W v.val \ W):ℝ)) := by
  have e := sum_le_sum (s:=Wᶜ) fun _ hx => (c.graph.outG.aim c.sample c.edges _).chance_before c.sample (mem_compl.mp hx)
  simp only [sdiff_count,c.μ.linear_sum Wᶜ (fun x v => bit (x ∈ before c.G W v.val))]
  apply le_trans _ e
  rw [sum_const,nsmul_eq_mul]
  have eq : ((Wᶜ).card:ℝ) = n-(W.card:ℝ) := by
    apply eq_sub_of_add_eq
    exact_mod_cast (by rw [add_comm,card_add_card_compl,Fintype.card_fin] :
      Wᶜ.card + W.card = n)
  rw [eq]
  have z := expected_nn W c.d
  have w : (W.card:ℝ) ≤ expected W c.d*n := by
    rw [expected_total c.tall]
    exact le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr c.graph.pos)
  linarith only [mul_le_mul_of_nonneg_right w z,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) W.card) (sq_nonneg (expected W c.d)),
    mul_nonneg c.sample.bounds.1.le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) W.card) z)]

def loss (keep : Bool) (W : Finset (Fin n)) (v : A n) :=
  (W.card:ℝ)*amount keep c.d - (spread keep c.G W v.val).card

lemma loss_mean (keep : Bool) (W : Finset (Fin n)) :
    c.μ.mean (c.loss keep W) ≤ (5*fine n+5*expected W c.d)*((W.card:ℝ)*c.d) := by
  have m (v : A n) (_ : v ∈ c.B) :
      c.loss keep W v ≤ (W.card:ℝ)*c.d - (#(before c.G W v.val \ W):ℝ) := by
    cases keep
    · exact sub_le_sub_left (Nat.cast_le.mpr (card_le_card sdiff_subset)) _
    have a : (#(W ∪ before c.G W v.val):ℝ) =
        W.card + (#(before c.G W v.val \ W):ℝ) := by
      have e := card_sdiff_add_card_inter (before c.G W v.val) W
      have t := card_union_add_card_inter W (before c.G W v.val)
      rw [inter_comm] at e
      exact_mod_cast (show #(W ∪ before c.G W v.val) =
        W.card + #(before c.G W v.val \ W) by omega)
    simp only [loss,amount,spread,ite_true,a]
    linarith only
  have u := c.μ.mono m
  rw [c.μ.mean_sub,c.μ.const] at u
  have t := c.new_size W
  rw [expected_total c.tall] at t
  linarith only [u,t]

lemma low_loss (keep : Bool) (hs : 0 < s) (thin : (W.card:ℝ) ≤ 4*s)
    (price : 40*fine n+160*(s*((c.d:ℝ)/n)) ≤ a) :
    gain ≤ c.μ.prob (fun v => c.loss keep W v ≤ a*(s*amount keep c.d)) := by
  have p := c.sample.bounds.1
  have q := c.pos
  have z := amount_ge keep c.d
  have t : 0 < a := lt_of_lt_of_le (by positivity) price
  have b : 0 < amount keep c.d := by linarith only [q,z]
  apply often c.μ (by positivity) (fun v _ => sub_nonneg.mpr (spread_cap keep c.graph.outG W v.val))
  apply (mul_le_mul_of_nonneg_left (c.loss_mean keep W) (by norm_num : (0:ℝ) ≤ 2)).trans
  have u : expected W c.d ≤ 4*s*((c.d:ℝ)/n) :=
    mul_le_mul_of_nonneg_right thin (by positivity)
  have h := mul_le_mul (add_le_add_right
    (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 5)) (5*fine n))
    (mul_le_mul thin z (Nat.cast_nonneg _) (by positivity)) (by positivity)
    (by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right price (show 0 ≤ s*amount keep c.d by positivity)]

end Data

end Diameter250.Initial.Tri
