import Improved.WatchPairs
import Improved.ShortPoint
import Improved.PositivePart

/-!
# Repeated relabelling forces narrow lists for almost every point
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


/-- The constant is absolute. Only large values of s need the list argument. -/
def Wide (s : ℝ) : Prop := 10000 ≤ s ∧ (4:ℝ)^(20000*50:ℕ) ≤ s

def repeats (k : ℕ) := tests (50*k)

lemma many_cost (hs : Wide s) (hk : 1 ≤ k) :
    (4:ℝ)^repeats k * 10000 * s^(8*k) ≤ (√s)^(50*k) := by
  have os : 1 ≤ s := le_trans (by norm_num) hs.1
  have p : (4:ℝ)^repeats k ≤ s^k := by
    rw [repeats,tests,← mul_assoc,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hs.2 _
  have q : (√s)^(50*k) = s^(25*k) := by
    rw [show 50*k = 2*(25*k) by omega,pow_mul,Real.sq_sqrt (by linarith only [os])]
  rw [q]
  have z := mul_le_mul p hs.1 (by norm_num) (by positivity)
  apply (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ s^(8*k))).trans
  rw [← pow_succ,← pow_add]
  exact pow_le_pow_right₀ os (by omega)

lemma small_probability (hs : Wide s) (hk : 1 ≤ k) (hn : 0 < (n:ℝ))
    (h : (√s)^(50*k)*p ≤ (4:ℝ)^repeats k) :
    p ≤ (n/s^(8*k))/n/10000 := by
  have sp : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  rw [show (n/s^(8*k))/n/10000 = (1:ℝ)/(10000*s^(8*k)) by field_simp]
  apply le_of_mul_le_mul_left _ (pow_pos (Real.sqrt_pos.mpr sp) (50*k))
  apply h.trans
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← mul_assoc]
  exact many_cost hs hk

lemma amplify {μ : Babai.Law (ball S r)} (h : Draw μ) (hr : 0 ≤ r)
    (hs : Wide s) (hk : 1 ≤ k) (hu : (n:ℝ)/1000 ≤ (limited S (10*r) T (n/√s)).card) :
    ∃ P : Finset (Fin n), (P.card:ℝ) ≤ repeats k*(T.card:ℝ) ∧
      (99/100:ℝ)*n ≤ (trusted S (8*r) P (n/s^(8*k))).card := by
  let U := limited S (10*r) T (n/√s)
  let J := fun v : Fin (repeats k) → A n => trusted S (8*r) (collect T v) (n/s^(8*k))
  suffices w : ∀ x, (μ.iid (repeats k)).prob (fun v => x ∉ J v) ≤ 1/1000 by
    obtain ⟨v,_,c⟩ := most_points _ J w
    exact ⟨_,collect_bound T v,c⟩
  intro x
  have np := h.tall.pos
  have sp : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  have lp : 1 ≤ √s := Real.le_sqrt_of_sq_le (by linarith only [hs.1])
  apply le_trans ((μ.iid (repeats k)).prob_mono (Q:=fun v =>
    ¬ ((alternatives S (8*r) (collect T v) x).card:ℝ) ≤ n/s^(8*k))
    (fun _ _ hx c => hx (in_trust.mpr c)))
  refine few_bad _ (fun v => 50*k ≤ hits U x v)
    (fun v => alternatives S (8*r) (collect T v) x) (by positivity) ?_ ?_
  · simp only [not_le]
    exact few_hits h hu x (by omega)
  intro y
  by_cases e : x = y
  · have d : ∀ v : Fin (repeats k) → A n,
        ¬ (50*k ≤ hits U x v ∧ y ∈ alternatives S (8*r) (collect T v) x) :=
      fun _ a => (in_alt.mp a.2).1 e.symm
    exact ((μ.iid (repeats k)).cap _ 0 (fun v _ => (bit_no (d v)).le)).trans (by positivity)
  apply le_trans ((μ.iid (repeats k)).prob_mono (Q:=fun v => 50*k ≤ hits U x v ∧
    y ∈ imagesAt S (8*r) (collect T v) x) (fun _ _ a => ⟨a.1,(in_alt.mp a.2).2⟩))
  exact small_probability hs hk np (survive h hr lp e T _ _)

namespace Kit
variable {K : ℝ} (D : Kit S r a s K b)

include D in
lemma profile (hn : (seed K:ℝ) ≤ n) (hs : Wide s) (hk : 1 ≤ k) :
    ∃ P : Finset (Fin n), (P.card:ℝ) ≤ repeats k * profileFee K b n ∧
      (99/100:ℝ)*n ≤ (trusted S (8*r) P (n/s^(8*k))).card := by
  obtain ⟨T,f,u⟩ := D.positive_part hn (by linarith only [hs.1])
  obtain ⟨P,c,d⟩ := amplify D.draw D.pos hs hk u
  exact ⟨P,c.trans (mul_le_mul_of_nonneg_left f (by positivity)),d⟩

end Kit

end Diameter250.Initial.Duo
