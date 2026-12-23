import Improved.Projection

/-!
# A block of one-entry transport steps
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

/-- Pin b−6 letters permanently. Only the remaining prefix must be
paid for when testing another random translate of the same slice. -/
theorem advance (hn : Tall n) (amp : Ample n) (rad : (n:ℝ)^8 ≤ r)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S)
    (low : 6 ≤ b) (mix : Level S r b) (above : b < k+2) (locality : k+2 ≤ b+width n)
    (top : k+2 ≤ stop n) (reach : Reaches (ball S r) (Tuples n (k+1))) :
    Reaches (ball S (step n*r)) (Tuples n (k+2)) := by
  by_contra miss
  obtain ⟨P,G,H,d,q⟩ := obstruction hn top (le_trans (by positivity) rad) reach miss
  have p := q.pins
  obtain ⟨I,sub,size⟩ := exists_subset_card_eq (by omega : b-6 ≤ P.card)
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
  obtain ⟨ν,hν⟩ := e.sampling hn hm lm (by omega : I.card+6 ≤ b) mix
  have z := e.diagram q sub hm total (by have := width_le hm near hn;omega)
  let o : Scene (e.short S) ((m:ℝ)*(2*m)) :=
    ⟨_,_,_,_,_,ν,z,e.shifts hn lm rad q,le_rfl,hν⟩
  exact o.impossible (e.escape hn hm lm (by omega) v far)

lemma step_size (hn : Tall n) :
    1 ≤ step n ∧ log (step n) ≤ 2001/1000*height n := by
  have p := hn.plus
  have a : 2*log (n:ℝ)^2 ≤ (stages n:ℝ) := Nat.le_ceil _
  have b : (stages n:ℝ) < 2*log (n:ℝ)^2+1 := Nat.ceil_lt_add_one (by positivity)
  have u : 1 ≤ log (n:ℝ)^2 := one_le_pow₀ (by linarith only [hn.L])
  have l : 1 ≤ step n := by unfold step;linarith only [u,a]
  refine ⟨l,?_⟩
  apply (log_le_log (zero_lt_one.trans_le l) (show step n ≤ 48*log (n:ℝ)^2 by
    unfold step; linarith only [u,b])).trans
  rw [log_mul (by norm_num) (by positivity),log_pow,ht hn]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<48),hn.deep]

theorem block (hn : Tall n) (amp : Ample n) (rad : (n:ℝ)^8 ≤ r)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (low : 6 ≤ b)
    (mix : Level S r b) (locality : j ≤ width n) (top : b+j ≤ stop n) :
    Reaches (ball S (step n^j*r)) (Tuples n (b+j)) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul,Nat.add_zero]
    exact fun x g => mix.transport (by omega) x (g • x)
  | succ j ih =>
    have cost : r ≤ step n^j*r :=
      le_mul_of_one_le_left (le_trans (by positivity) rad) (one_le_pow₀ (step_size hn).1)
    have prev := ih (by omega) (by omega)
    rw [pow_succ',mul_assoc,show b+(j+1)=b+j-1+2 by omega]
    rw [show b+j=b+j-1+1 by omega] at prev
    exact advance hn amp (rad.trans cost) v far low (mix.radius cost)
      (by omega) (by omega) (by omega) prev

end Diameter250.Initial
