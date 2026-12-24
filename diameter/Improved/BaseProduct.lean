import Improved.Width

/-!
# Composing the initial graph with independent relabellings
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


/-- We allow added diagonal edges when the initial bound is one. -/
structure Base (S : Finset (A n)) (r a : ℝ) where
  μ : Babai.Law (ball S r)
  draw : Draw μ
  pos : 0 ≤ r
  two : 2 ≤ a
  cap : 2*a ≤ n
  P : Finset (Fin n)
  F : Rows n
  J : Rows n
  pins : P.card ≤ 1
  action : Guarded S (20*r) P F J
  deg : Caps J a
  enough : (1-2/log (n:ℝ)^2)*n*a ≤ total F
  simple : 10 ≤ a → Loopless F

def loss (n : ℕ) (a : ℝ) (i : ℕ) :=
  i*(2/log (n:ℝ)^2+1/n)+4*a^i/n

namespace Base
variable (D : Base S r a)
include D
lemma price : 0 < a := lt_of_lt_of_le (by norm_num) D.two

lemma add_loss (i : ℕ) :
    loss n a i + 2/log (n:ℝ)^2 + 1/(n:ℝ)+2*a^i*a/n ≤ loss n a (i+1) := by
  unfold loss
  push_cast
  rw [pow_succ a i]
  have q := mul_le_mul_of_nonneg_right D.two (pow_nonneg D.price.le i)
  have u := div_le_div_of_nonneg_right q (Nat.cast_nonneg (α:=ℝ) n)
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [u]

lemma compose (j : ℕ) :
    ∃ (P : Finset (Fin n)) (F J : Rows n), P.card ≤ j ∧ Guarded S (18*r) P F J ∧ Caps J (a^j) ∧
      (1-loss n a j)*n*a^j ≤ total F := by
  have rp := D.pos
  have ap := D.price
  induction j with
  | zero =>
    refine ⟨∅,diagonal n,diagonal n,by simp,?_,?_,?_⟩
    · refine ⟨le_rfl,?_⟩
      intro g hg x y hy
      simp only [diagonal,mem_singleton] at hy ⊢
      rw [hy]
    · refine ⟨fun x => by simp [diagonal],fun x => ?_⟩
      have e : col (diagonal n) x = {x} := by ext y;simp [diagonal,eq_comm]
      simp [e]
    have y : total (diagonal n) = n := by simp [total,diagonal]
    rw [y,pow_zero,mul_one]
    apply mul_le_of_le_one_left (Nat.cast_nonneg _)
    have p := D.draw.tall.plus
    unfold loss
    exact sub_le_self _ (by positivity)
  | succ i ih =>
    obtain ⟨P,F,J,pc,h,c,q⟩ := ih
    obtain ⟨σ,u,t⟩ := add_factor D.draw (D.deg.down D.action.sub) ap.le D.enough
      (c.down h.sub) q
    have g := D.action.move rp (s:=18*r) (by positivity) u (by linarith)
    refine ⟨P ∪ pull σ D.P,_,_,?_,h.join g,?_,?_⟩
    · apply (card_union_le _ _).trans
      rw [pull_size]
      exact Nat.add_le_add pc D.pins
    · rw [pow_succ]
      exact c.join (D.deg.renamed σ) (by positivity) ap.le
    apply le_trans _ t
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (D.add_loss i) _) (Nat.cast_nonneg _)) (by positivity)

end Base

end Diameter250.Initial.Duo
