import Improved.ThreeQuery
import Improved.WideSlice
import Improved.Blocks

/-!
# From three to four letters

Use a smaller error in the clipping argument for this one step. An
inverse square logarithm suffices. All the extra factors in the word
length are polylogarithmic.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

open Equiv Build

lemma sample3 (hn : Tall n) (mix : Level S r 3) :
    ∃ μ : Babai.Law (ball S r), Sample μ (fine n) 3 := by
  obtain ⟨room,μ,h⟩ := mix
  refine ⟨μ,hn,le_rfl,finer hn,?_⟩
  intro T x y ht hx hy D read pos
  let f (i : Fin n) (σ : Sym n) := D σ (σ i)
  have q (i : Fin n) : Queries (insert i T) (f i) := by
    intro σ τ e
    unfold f
    rw [read _ _ (fun _ hj => e _ (mem_insert_of_mem hj)),e _ (mem_insert_self _ _)]
  have u (i : Fin n) := query_diff h room
    (by have := card_insert_le i T;omega : (insert i T).card ≤ 3)
    (q i) (fun _ => pos _ _)
  have same : (randomPerm n).mean (f x) = (randomPerm n).mean (f y) := by
    refine Eq.trans ?_ (Pair.right_shift (swap y x) (f y))
    apply Babai.Law.congr
    intro σ _
    unfold f
    rw [read _ _ (Pair.swap_fixed hy hx σ),Perm.mul_apply,swap_apply_left]
  have v := u y
  rw [←same] at v
  have z : 10*precision n 3 ≤ fine n := by
    have l := pow_le_pow_right₀ hn.one.le (by decide : 1 ≤ 10*(3:ℕ))
    rw [pow_one] at l
    apply le_trans (mul_le_mul_of_nonneg_left (inv_anti₀ hn.pos l) (by norm_num : (0:ℝ) ≤ 10))
    rw [←div_eq_mul_inv,div_le_iff₀ hn.pos]
    linarith only [spare_delta hn]
  exact ratio_approx (u x) v (Babai.Law.lower _ _ _ fun _ _ => pos _ _) z
    (by linarith only [(Initial.tiny hn).2,finer hn]) (by have := hn.plus;unfold fine;positivity)

lemma shifts (hr : cost S ≤ r) (a : Full S r 2 P G H d) :
    Shifts S (cost S) (ball S r) P G H := by
  intro v hv g hg pin x y he
  let w := v*g*v⁻¹
  have p : 0 ≤ r := (cost_nonneg S).trans hr
  have hw : w ∈ ball S (3*r) :=
    ball_mono (by linarith only : r+2*r ≤ 3*r) (conjugate_length p p (ball_mono hr hg) hv)
  have fix : Pins w P := by
    intro i hi
    change v.val (g.val (v.val.symm i)) = i
    rw [pin _ (mem_image_of_mem _ hi),apply_symm_apply]
  have e := a.acts _ hw fix he
  have move (i : Fin n) : w.val (v.val i) = v.val (g.val i) := by
    change v.val (g.val (v.val.symm (v.val i))) = _
    rw [symm_apply_apply]
  rw [move,move] at e
  exact e

lemma escape (hn : Tall n) (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ))
    (far : Far S) : Escape S := by
  intro T cap
  have u := mul_lt_mul_of_pos_right cap hn.plus
  rw [←rpow_add_one hn.plus.ne'] at u
  have b := u.trans_le (rpow_le_rpow_of_exponent_le (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
    (by norm_num : (151:ℝ)/100+1 ≤ 257/100))
  obtain ⟨g,hg,ne,p⟩ := nontrivial_fixer (by have := hn.size;omega) (anchor_nonneg S)
    (rfl : T.card = T.card) (b.trans_le (anchor_volume v))
  have rad : 2*anchor S ≤ 2*(n:ℝ) := mul_le_mul_of_nonneg_left (anchor_le hn S) (by norm_num)
  exact ⟨g,hg,p,far g (ball_mono rad hg) ne⟩

lemma source_row (hn : Tall n) (u : (1-2*fine n)*n*d ≤ (G.card:ℝ)) :
    ∃ x, (1-4*fine n)*d ≤ (#(row G x):ℝ) := by
  let : NeZero n := ⟨by have := hn.size;omega⟩
  have e : (∑ _ : Fin n, (1-4*fine n)*d) ≤ ∑ i, (#(row G i):ℝ) := by
    rw [row_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_trans _ u
    have t := hn.plus
    have p : 0 < fine n := by unfold fine;positivity
    linarith only [mul_nonneg p.le (show 0 ≤ (n:ℝ)*d by positivity)]
  obtain ⟨x,_,h⟩ := exists_le_of_sum_le univ_nonempty e
  exact ⟨x,h⟩

def margin (n : ℕ) := ⌈100*log (n:ℝ)^2⌉₊

lemma margin_size (hn : Tall n) :
    1000 ≤ margin n ∧ 100 ≤ (margin n:ℝ)*fine n := by
  have m : 100*log (n:ℝ)^2 ≤ (margin n:ℝ) := Nat.le_ceil _
  constructor
  · exact_mod_cast (show (1000:ℝ) ≤ margin n by nlinarith only [hn.L,m])
  rw [fine,←div_eq_mul_inv,le_div_iff₀ (sq_pos_of_pos hn.plus)]
  exact m

lemma expansion (hn : Tall n) (hr : cost S ≤ r) (mix : Level S r 3)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (top : 4 ≤ stop n) :
    Grows S (r+(3*r+3*r)) 4 (margin n^5*1) := by
  by_contra fail
  have rp : 0 ≤ r := (cost_nonneg S).trans hr
  have f := hn.plus
  obtain ⟨P,G,H,d,q,t⟩ := scaled_obstruction (k:=2) hn (margin_size hn).1
    (by unfold fine;positivity : 0 < fine n) (finer hn) (margin_size hn).2
    (by push_cast;linarith only [spare_delta hn]) top rp rp (Grows.base (by decide) mix)
    le_rfl fail
  have small : P.card ≤ root n := by have := root_big hn;have := q.pins;omega
  have graph : Diagram P G H d :=
    ⟨hn,q.pos,by have := q.half;omega,small,q.sub,q.bounded,q.edges⟩
  obtain ⟨μ,samp⟩ := sample3 hn mix
  obtain ⟨o,m⟩ := source_row hn t
  let c : Data S := ⟨P,G,H,d,_,μ,graph,q.pins,t,shifts hr q,samp,o,m⟩
  exact c.impossible (escape hn v far)

end Diameter250.Initial.Tri
