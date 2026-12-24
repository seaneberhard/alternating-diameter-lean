import Improved.Projection
import Improved.WideSlice
import Improved.Blocks

/-!
# Expanding a whole block by the same law
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
open Filter
variable {a b j : ℕ}

def width (n : ℕ) := root n / 4

def Ample (n : ℕ) := ∀ m : ℕ, n ≤ 2*m → Tall m

lemma eventually_ample : ∀ᶠ n : ℕ in atTop, Ample n := by
  obtain ⟨u,threshold⟩ := eventually_atTop.1 eventually_tall
  filter_upwards [eventually_ge_atTop (2*u)] with n h
  exact fun m e => threshold _ (by omega)

lemma width_le (hm : Tall m) (le : n ≤ 2*m) (hn : Tall n) : width n + 6 ≤ root m := by
  have mp := hm.pos
  have h := Real.log_le_log hn.pos (show (n:ℝ) ≤ 2*m by exact_mod_cast le)
  rw [log_mul (by norm_num) mp.ne'] at h
  have q : log (n:ℝ) ≤ 4*log (m:ℝ) := by linarith only [h,hm.L,log_two_lt_d9]
  have u : √(log (n:ℝ)) ≤ 2*√(log (m:ℝ)) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hm.plus.le]
    linarith only [q]
  have a : root n ≤ 2 * root m := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact u.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
  unfold width
  have := root_big hm
  omega

lemma ample_size (hn : Tall n) (small : a ≤ stop n) (e : m+a = n) : n ≤ 2*m := by
  have q := Real.log_le_sub_one_of_pos hn.pos
  have h : 2*(a:ℝ) ≤ n := by
    linarith only [q,short_stop hn,Nat.cast_le (α:=ℝ) |>.mpr small,hn.plus]
  have y : 2*a ≤ n := by exact_mod_cast h
  omega

/-- Pin b−4 letters permanently. Only the remaining prefix must be
paid for when testing another random translate of the same slice. -/
theorem advance {L : ℕ} (hn : Tall n) (amp : Ample n) (rad : (n:ℝ)^(301/100:ℝ) ≤ r)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S)
    (low : 4 ≤ b) (mix : Level S r b) (above : b < k+2) (locality : k+2 ≤ b+width n)
    (top : k+2 ≤ stop n) (hR : 0 ≤ R) (large : 1 ≤ L)
    (gap : Grows S R (k+1) L) : Grows S (R+(3*r+3*r)) (k+2) (toll*L) := by
  by_contra miss
  obtain ⟨P,G,H,d,q⟩ := obstruction hn top (le_trans (by positivity) rad) hR gap large miss
  have p := q.pins
  obtain ⟨I,sub,size⟩ := exists_subset_card_eq (by omega : b-4 ≤ P.card)
  let m := Fintype.card {x : Fin n // x ∉ I}
  let e : Active I m := (Fintype.equivFin _).symm
  have total : m + I.card = n := by
    unfold m
    rw [Fintype.card_subtype_compl, Fintype.card_fin,Fintype.card_coe]
    have y := mix.1
    omega
  have near := ample_size hn (by omega : I.card ≤ stop n) total
  have hm := amp m near
  have lm : m ≤ n := by omega
  obtain ⟨ν,hν⟩ := e.sampling hn hm lm (by omega : I.card+4 ≤ b) mix
  have z := e.diagram q sub hm total (by have := width_le hm near hn;omega)
  let o : Scene (e.short S) ((m:ℝ)*(2*m)) :=
    ⟨_,_,_,_,_,ν,z,e.shifts hn lm rad q,le_rfl,hν⟩
  exact o.impossible (e.escape hn hm lm (by omega) v far)

theorem expand_block (hn : Tall n) (amp : Ample n) (rad : (n:ℝ)^(301/100:ℝ) ≤ r)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (low : 4 ≤ b)
    (mix : Level S r b) (locality : j ≤ width n) (top : b+j ≤ stop n) :
    Grows S ((1+6*(j:ℝ))*r) (b+j) (toll^j) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero,one_mul,pow_zero,Nat.add_zero]
    exact Grows.base (by omega) mix
  | succ j ih =>
    have prev : Grows S ((1+6*(j:ℝ))*r) (b+j) (toll^j) := ih (by omega) (by omega)
    have hr : 0 ≤ r := le_trans (by positivity) rad
    rw [pow_succ',Nat.cast_succ,
      show (1+6*((j:ℝ)+1))*r = (1+6*(j:ℝ))*r + (3*r+3*r) by ring,
      show b+(j+1)=b+j-1+2 by omega]
    rw [show b+j=b+j-1+1 by omega] at prev
    intro X Y push small
    exact advance (k:=b+j-1) hn amp rad v far low mix (by omega) (by omega) (by omega)
      (by positivity) (pow_pos toll_pos j) prev push small

theorem block (hn : Tall n) (amp : Ample n) (rad : (n:ℝ)^(301/100:ℝ) ≤ r)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (low : 4 ≤ b)
    (mix : Level S r b) (locality : j ≤ width n) (top : b+j ≤ stop n) :
    Reaches (ball S (step n^width n*r)) (Tuples n (b+j)) := by
  have gap : Grows S ((1+6*(j:ℝ))*r) (b+j) (toll^j) := expand_block hn amp rad v far low mix locality top
  have hr : 0 ≤ r := le_trans (by positivity) rad
  have big : height n ≤ (width n:ℝ) := by
    have v : root n ≤ 5*width n := by
      unfold width
      have := root_big hn
      omega
    have u : (root n:ℝ) ≤ 5*width n := by exact_mod_cast v
    linarith only [u,root_lo hn,lowerH hn]
  have c : ((b+j:ℕ):ℝ) ≤ log (n:ℝ) :=
    (Nat.cast_le.mpr top).trans (by linarith only [short_stop hn,hn.plus])
  apply (gap.transport hn (by positivity) c).mono
  apply ball_mono
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (pay_block_aux toll_pos toll_log hn locality big) hr

end Diameter250.Initial
