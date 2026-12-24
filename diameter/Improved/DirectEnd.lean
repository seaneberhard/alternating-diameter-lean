import Improved.DirectRows
import Improved.DuoFees

/-!
# Accounting for the direct row test
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


def draws_row (n : ℕ) := 1000000*root n^3

lemma row_cost (hn : Tall n) (hs : 19/10 ≤ s) (small : s ≤ 1000*root n) :
    (n:ℝ)^2*(1-1/(10*s))^draws_row n < 1 := by
  have sp : 0 < s := by linarith only [hs]
  have p : 0 < 1-1/(10*s) := sub_pos.mpr ((div_lt_one (by positivity)).mpr
    (by linarith only [hs]))
  apply cover_cost hn p
  have e : 1/(10*s) ≤ -log (1-1/(10*s)) := by
    linarith only [log_le_sub_one_of_pos p]
  apply le_trans _ (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold draws_row
  push_cast
  have k := root_pos hn
  linarith only [mul_le_mul_of_nonneg_right (root_sq n) sp.le,
    mul_le_mul_of_nonneg_left small (sq_nonneg (root n:ℝ)),pow_pos k 3]

lemma direct {ν : Babai.Law (ball S r)} (h : Draw ν) (hr : 0 ≤ r)
    (hs : 19/10 ≤ s) (small : s ≤ 1000*root n)
    (p : P.card ≤ 3) (g : Guard S (18*r) P U V)
    (lo : (9/10:ℝ)*n ≤ s*U.card) (hi : s*V.card ≤ (n:ℝ)) :
    Controls S (8*r) (allowance n) := by
  obtain ⟨v,hv,b⟩ := sample_all ν (fun x y σ => σ.val x ∈ U ∧ σ.val y ∉ V)
    (fun _ _ xy => row_chance h xy hs lo hi) (row_cost h.tall hs small)
  refine ⟨collect P v,?_,?_⟩
  · apply (collect_bound P v).trans
    apply le_trans _ (allowance_base h.tall)
    have c : (P.card:ℝ) ≤ 3 := by exact_mod_cast p
    have k := root_pos h.tall
    unfold draws_row
    push_cast
    linarith only [mul_le_mul_of_nonneg_left c (pow_pos k 3).le,
      mul_le_mul_of_nonneg_right (root_upper h.tall) k.le,mul_pos h.tall.plus k]
  intro σ hσ
  have e (x : Fin n) : σ.val x = x := by
    by_contra ne
    obtain ⟨i,u,w⟩ := b x (σ.val x) (Ne.symm ne)
    have a := g.move hr (s:=8*r) (by positivity) (pool_mem.mp hv i) (by linarith)
    exact w (in_pull.mp (a.act (hσ.collect i) (in_pull.mpr u)))
  exact little_support (Y:=univ) (by simp;linarith only [h.tall.pos]) (fun x _ => e x)

end Diameter250.Initial.Duo
