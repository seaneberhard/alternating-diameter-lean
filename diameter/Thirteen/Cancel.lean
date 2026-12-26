import Improved.Powers
import Thirteen.Compact
import Thirteen.FirstCount

/-! Counting all conjugates with conjugators in the intermediate ball
lets us eliminate the size of that ball from the bound on list images. -/

noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.XIII

variable {n N a b d m l : ℕ} {u w : A n} {S : Finset (A n)} {r : ℝ}

/-- Use the fibre estimate at twice the original radius. -/
theorem second_count (pr : Prepared S (2*r) w N) (ha : 0 < a) (ha' : a ≤ N) :
    (ball S (6*r)).card ≤
      (commuters S (12*r) w).card * rootFactor n * (conjugates S (6*r) (w^a)).card := by
  classical
  rw [show 12*r = 6*(2*r) by ring]
  unfold conjugates
  refine Finset.card_le_mul_card_image (f:=signal (w^a)) (ball S (6*r)) _ ?_
  intro z _
  refine pr.fibre (fun g : A n => g⁻¹) ha ha' ?_ ?_ ?_
  · intro g hg
    rw [show 3*(2*r) = 6*r by ring]
    exact mem_ball_inv (Finset.mem_filter.mp hg).1
  · exact fun _ _ _ _ e => inv_injective e
  intro g hg h hh
  have e := (Finset.mem_filter.mp hg).2.trans (Finset.mem_filter.mp hh).2.symm
  simpa only [signal,inv_inv] using e

/-- The two fibre estimates and the decoding estimate give a single
ratio of ball sizes. -/
theorem cancel_card {D C F : ℕ}
    (hfirst : (ball S r).card * D ≤ C * rootFactor n * (ball S (6*r)).card)
    (hsecond : (ball S (6*r)).card ≤ C * rootFactor n * F)
    (hdecode : C * (C * F) ≤ n^2 * (ball S (40*r)).card) :
    (D:ℝ) ≤ (n:ℝ)^2 * (rootFactor n:ℝ)^2 * exp (volume S (40*r) - volume S r) := by
  have h : D * (ball S r).card ≤ n^2 * (rootFactor n)^2 * (ball S (40*r)).card := by
    calc
      _ = (ball S r).card * D := Nat.mul_comm _ _
      _ ≤ _ := hfirst
      _ ≤ _ := Nat.mul_le_mul_left _ hsecond
      _ = (rootFactor n)^2 * (C * (C * F)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdecode
      _ = _ := by ring
  unfold volume
  rw [Real.exp_sub,Real.exp_log (card_pos _ _),Real.exp_log (card_pos _ _),
    ← mul_div_assoc,le_div_iff₀ (card_pos _ _)]
  exact_mod_cast h

/-- A bound independent of the length of the list. The tested letters
have period d under the original permutation u. -/
theorem list_bound (g : Reduced u b) (f : Palette (u^b) (Cover.capN n/b) m)
    (hn : Room n) (en : Cover.Enough n) (hr : 0 ≤ r)
    (pw : ShortPowers S r (u^b) (Cover.capN n/b)) (h : Level S r (start n))
    (sep : Tight S (28*r)) (T : Fin l → Fin n) (hd : 0 < d) (hd' : d ≤ n) :
    ((listImages S r T (colour u d)).card:ℝ) ≤
      (n:ℝ)^2 * (rootFactor n:ℝ)^2 * exp (volume S (40*r) - volume S r) := by
  let w := u^b
  have up : Cover.capN n/b ≤ n^3 :=
    (Nat.div_le_self _ _).trans (Cover.cap_le_cube (by have := hn.size; omega))
  have pr : Prepared S (2*r) w (Cover.capN n/b) :=
    ⟨hn,by positivity,sep.mono (by linarith),f.balanced,up,pw.mono (by linarith)⟩
  have sub : colour u d ⊆ fixed (w^d) := by
    unfold w
    rw [← pow_mul,mul_comm b d]
    exact colour_fixed (dvd_mul_right d b)
  have dn := hd'.trans f.enough
  have h₁ := first_count pr hr T (D:=listImages S r T (colour u d)) hd dn (pw d hd dn)
    (Finset.filter_subset _ _) (fun _ hy =>
      funext fun i => mem_fixed.mp (sub ((Finset.mem_filter.mp hy).2 i)))
  obtain ⟨j,hj,hj',he⟩ := f.witness
  have h₂ := second_count pr hj hj'
  have mm := (sep _ (ball_mono (by linarith : r ≤ 28*r) (pw j hj hj'))
    (f.nontriv j hj hj')).le
  rw [he] at mm
  obtain ⟨t,q,sc,hs,hh⟩ := choices g f hn en mm
  obtain ⟨μ,hm⟩ := draw h sc
  let U := commuters S (12*r) w
  let F := conjugates S (6*r) (w^j)
  have hU : U ⊆ ball S (12*r) := fun _ ha => (mem_commuters.mp ha).1
  have hc : ∀ v ∈ U, v*w = w*v := fun _ ha => (mem_commuters.mp ha).2
  have hF : F ⊆ ball S (13*r) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    rw [show 13*r = r+2*(6*r) by ring]
    exact conjugate_length hr (by positivity) (pw j hj hj') hz
  have hf : ∀ v ∈ F, (fixed v).card = m := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hv
    exact (fixed_conjugate z _).trans he
  have h₃ := compact hm f (fun _ h => h) (sep.mono (by linarith : 24*r ≤ 28*r))
    hr hU hc hF hf hh hs
  exact cancel_card h₁ h₂ h₃

end Diameter250.XIII
