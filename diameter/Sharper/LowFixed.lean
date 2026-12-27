import LowMid
/-! Check the pair kernel at the shorter probe radius in Faster/Fixed.
On success retain the actual tuple transport. This avoids obtaining
the same transport again from the logarithmic volume. -/
noncomputable section
open Real Filter GroupDiameter Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.LowFixed
open Diameter250.XIII
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n : ℕ} {S B : Finset (A n)} {F : Finset (Fin n)} {g : A n}
    {x : Fin n} {r q : ℝ}

private lemma fixed_pair_price (hn : Room n) (t : Size n q) (hr : 0 ≤ r) :
    (repetitions n 1:ℝ) * ((2*q^2+2)*(10^15*pathLength n)) * ((1000*log (n:ℝ))^2*r+4*r) ≤ q^3*r := by
  have l := hn.plus
  have qp := t.pos
  have rep : (repetitions n 1:ℝ) ≤ 23*log (n:ℝ) := by
    unfold repetitions
    rw [Nat.cast_one]
    have a := Nat.ceil_lt_add_one (show 0 ≤ 22*1*log (n:ℝ) by positivity)
    linarith only [a,hn.L]
  have cap : (23*4*10^15*50*5*1000^2)*log (n:ℝ)^4 ≤ q := by
    have poly : log (n:ℝ)^10 ≤ q := by
      have root : (n:ℝ)^(1/1000:ℝ) = q := by
        rw [← t.total, ← rpow_natCast_mul t.pos.le]
        norm_num
      rw [← root]
      exact hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
    apply le_trans _ poly
    rw [show (10:ℕ)=6+4 by decide,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans _ (le_self_pow₀ (by linarith only [hn.L] : 1 ≤ log (n:ℝ)) (by decide))
    linarith only [hn.long]
  have ord : 2*q^2+2 ≤ 4*q^2 := by
    linarith only [one_le_pow₀ t.one (n:=2)]
  have short : 1 ≤ (1000*log (n:ℝ))^2 :=
    one_le_pow₀ (by linarith only [hn.L])
  have width : (1000*log (n:ℝ))^2*r+4*r ≤ 5*(1000*log (n:ℝ))^2*r := by
    linarith only [le_mul_of_one_le_left hr short]
  unfold pathLength
  calc
    _ ≤ 23*log (n:ℝ) * (4*q^2*(10^15*(50*log (n:ℝ)))) * (5*(1000*log (n:ℝ))^2*r) :=
      mul_le_mul (mul_le_mul rep (mul_le_mul_of_nonneg_right ord (by positivity))
        (by positivity) (by positivity)) width (by positivity) (by positivity)
    _ = ((23*4*10^15*50*5*1000^2)*log (n:ℝ)^4) * (q^2*r) := by ring
    _ ≤ q * (q^2*r) := mul_le_mul_of_nonneg_right cap (by positivity)
    _ = _ := by ring

private lemma fixed_phase (hn : Room n) (t : Size n q) (hr : 0 < r)
    (d : WideBase S ((1000*log (n:ℝ))^2*r+4*r) q B F g x) (reach : PairReach B x q)
    (low : volume S (q^3*r) ≤ q^2) :
    WidePhase S (q^3*r) q (orb (gen B) x) F := by
  have qp := t.pos
  have l := hn.plus
  have pp := zero_lt_one.trans_le (pathLength_one hn.toLarge)
  let D := (2*q^2+2)*(10^15*pathLength n)
  have dp : 0 ≤ D := by unfold D; positivity
  have sp : 0 ≤ (1000*log (n:ℝ))^2*r+4*r := by positivity
  have rp : 1 ≤ (repetitions n 1:ℝ) := by
    unfold repetitions
    rw [Nat.cast_one]
    exact Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have price := fixed_pair_price hn t hr.le
  have test : D*((1000*log (n:ℝ))^2*r+4*r) ≤ q^3*r :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left dp rp) sp).trans
      (price.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ t.one (by decide)) hr.le))
  have small : volume (mark B) D ≤ q^2 :=
    (volume_mark dp sp d.short).trans ((volume_le (ball_mono test)).trans low)
  obtain ⟨μ,k⟩ := short_pair_kernel t d.trans d.dense reach (H:=q^2) (by positivity) small
  have base : (1000*log (n:ℝ))^2*r+4*r ≤ q^3*r := by
    have u := t.step (by decide : 1 < 3)
    have short := (Nat.le_ceil ((1000*log (n:ℝ))^2)).trans t.levels
    rw [pow_one] at u
    linarith only [mul_le_mul_of_nonneg_right short hr.le,mul_le_mul_of_nonneg_right u hr.le,le_mul_of_one_le_left hr.le t.one,hr]
  refine ⟨d.dense,_,μ,g,k,?_,?_,ball_mono base (d.short d.member),
    fun _ e => mem_fixed.mpr (d.fixed _ d.member _ e),
    fun _ e => stays (Subgroup.subset_closure d.member) e,d.active,d.bound⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := (mem_markImage _ _).mp hv
    exact ball_mono price (mark_short (by positivity) sp d.short hw)
  intro v hv y hy
  obtain ⟨w,_,rfl⟩ := (mem_markImage _ _).mp hv
  exact d.fixed.gen w.property hy

private lemma fixed_routing (hn : Room n) (t : Size n q) (hr : 0 < r)
    (lev : Level S r (start n)) (hg : g ∈ ball S ((1000*log (n:ℝ))^2*r))
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990)
    (low : volume S (q^3*r) ≤ q^2) {k : ℕ} (one : 1 ≤ k) (kq : 4*(k:ℝ) ≤ q^2) :
    Reaches (ball S (q^13*r)) (Tuples n k) := by
  have qp := t.pos
  obtain ⟨B,F,h,x,d,reach⟩ := wide_data13 t hr.le (by positivity) lev hg lo hi
  have a := fixed_phase hn t hr d reach low
  have p : q*r ≤ q^3*r :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ t.one (by decide)) hr.le
  have u := (le_mul_of_one_le_left hr.le t.one).trans p
  have short := (Nat.le_ceil ((1000*log (n:ℝ))^2)).trans t.levels
  have c := wide_start_phase t lev u (ball_mono ((mul_le_mul_of_nonneg_right short hr.le).trans p) hg) lo hi
  have e := wide_routing_strong t a (by positivity) d.many le_rfl c (empty_subset _)
    (reserve_full_fast t kq) one kq
  have small : (k:ℝ) ≤ q^2 := by linarith only [kq,Nat.cast_nonneg (α:=ℝ) k]
  have price : (k:ℝ)^5 * (q^3*r) ≤ q^13*r :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) small 5)
      (by positivity : 0 ≤ q^3*r)).trans_eq (by ring)
  intro X w
  obtain ⟨μ,_⟩ := e X (w • X) (fun _ => mem_univ _) (fun _ => mem_univ _)
  obtain ⟨v,hv⟩ := μ.nonempty
  obtain ⟨z,_,d⟩ := target_mem.mp hv
  exact ⟨v,ball_mono price z,d⟩

variable {t : ℕ} {e d c : ℝ}

private lemma direct_price (hn : Room n) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (he : 0 ≤ e) (pay : e + d + 1/10^12 ≤ c)
    (top : (t:ℝ) ≤ (n:ℝ)^d) :
    (repetitions n t:ℝ) * ((2*(n:ℝ)^e+2)*r) ≤
      (n:ℝ)^c*r := by
  have l := hn.plus
  have y := hn.pos
  have x : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have m : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have rep : (repetitions n t:ℝ) ≤ 23*(t:ℝ)*log (n:ℝ) := by
    have u := Nat.ceil_lt_add_one (show 0 ≤ 22*(t:ℝ)*log (n:ℝ) by positivity)
    unfold repetitions
    linarith only [u,one_le_mul_of_one_le_of_one_le x m]
  let H := (n:ℝ)^e
  have hH : 1 ≤ H := one_le_rpow hn.one.le he
  have ord : 2*H+2 ≤ 4*H := by linarith only [hH]
  have small : 92 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have b : 10000 ≤ log (n:ℝ)^9 := hn.L.trans (le_self_pow₀ m (by decide))
    linarith only [l,mul_le_mul_of_nonneg_right b l.le]
  have b : H * (n:ℝ)^d = (n:ℝ)^(e+d) := by
    unfold H
    rw [← rpow_add y]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ord (by positivity : 0 ≤ r))
    (Nat.cast_nonneg (repetitions n t))).trans
  have hp : 0 < H := zero_lt_one.trans_le hH
  apply (mul_le_mul_of_nonneg_right rep (by positivity)).trans
  calc
    _ = (92*log (n:ℝ)) * (H*(t:ℝ)) * r := by ring
    _ ≤ log (n:ℝ)^10 * (H*(n:ℝ)^d) * r := by gcongr
    _ ≤ _ := by
      rw [b]
      exact mul_le_mul_of_nonneg_right (hn.power pay) hr

private lemma direct_local (hn : Room n) (ht : 1 ≤ t) (kn : t+2 ≤ n) (hr : 0 < r)
    (he : 0 ≤ e) (pay : e + d + 1/10^12 ≤ c)
    (top : (t:ℝ) ≤ (n:ℝ)^d)
    (reach : Reaches (ball S r) (Tuples n t))
    (small : volume S ((n:ℝ)^c*r) < (n:ℝ)^e) :
    Level S ((n:ℝ)^c*r) t := by
  have price := direct_price hn ht hr.le he pay top
  let H := (n:ℝ)^e
  let R := r
  have l := hn.plus
  have hp : 0 < H := rpow_pos_of_pos hn.pos _
  have tp : 0 < (t:ℝ) := by positivity
  have rp : 0 < R := by unfold R; positivity
  have large : 1 ≤ (repetitions n t:ℝ) :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have paid : (2*H+2)*R ≤ (n:ℝ)^c*r :=
    (le_mul_of_one_le_left (by positivity) large).trans price
  have low := (volume_le (S:=S) (ball_mono paid)).trans small.le
  have tr := transitive kn
  obtain ⟨μ,hμ⟩ := @local_mix (A n) _ (Tuples n t) _ S R _ H _ tr
    hp.le rp low reach (repetitions n t)
  have y : Level S (repetitions n t * ((2*H+2)*R)) t :=
    ⟨kn,μ,hμ.weaken (enough_steps (by have := hn.size; omega))⟩
  exact y.radius price

theorem fixed_exit : ∀ᶠ n : ℕ in atTop,
    ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
      ∀ {r : ℝ}, 1 ≤ r → Level S r (start n) → ¬XIII.Separated804 S r →
        diam S ≤ (n:ℝ)^(6733/1000:ℝ)*r := by
  filter_upwards [eventually_room,LowMid.mid_exit, LowMid.mid_end_large, XIII.end_big,
    LowMid.routed_cost] with n hn mid large bigger final
  intro S hS r hr lev bad
  have pos := zero_lt_one.trans_le hr
  obtain ⟨q,t⟩ := size_of_large hn.toLarge
  rcases XIII.quick_middle t hS hr lev bad with done|⟨g,hg,lo,hi⟩
  · apply done.trans
    rw [← Real.rpow_natCast (n:ℝ) 6]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num)) pos.le
  have power (i : ℕ) : (n:ℝ)^((i:ℝ)/1000) = q^i := by
    rw [← t.total,←rpow_natCast_mul t.pos.le]
    rw [show ((1000:ℕ):ℝ) * ((i:ℝ) / 1000) = i by push_cast; ring, rpow_natCast]
  have expand (a : ℝ) (h : 0 ≤ a) : r ≤ (n:ℝ)^a*r :=
    le_mul_of_one_le_left pos.le (one_le_rpow hn.one.le h)
  have p2 : (n:ℝ)^(2/1000:ℝ) = q^2 := by simpa using power 2
  have p3 : (n:ℝ)^(3/1000:ℝ) = q^3 := by simpa using power 3
  have p13 : (n:ℝ)^(13/1000:ℝ) = q^13 := by simpa using power 13
  by_cases high : q^2 ≤ volume S (q^3*r)
  · rw [←p2,←p3] at high
    have dr := expand (3/1000) (by norm_num)
    apply (mid hS (hr.trans dr) (lev.radius dr)
      ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans high)).trans
    rw [←mul_assoc, ←rpow_add hn.pos]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le
  have biggerR := expand (18/1000) (by norm_num)
  by_cases big : (n:ℝ)^(3/1000:ℝ) ≤ volume S ((n:ℝ)^(18/1000:ℝ)*r)
  · apply (LowMid.mid_upper hn bigger large hS (hr.trans biggerR) (lev.radius biggerR) big).trans
    rw [←mul_assoc, ←rpow_add hn.pos]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le
  obtain ⟨k,_,third,_,lower,top,past⟩ := LowMid.mid_scale (a:=199998/100000000)
    (d:=199999/100000000) hn (by norm_num) (by norm_num) (by norm_num)
  have kt := past.two_le
  have four : 4 ≤ log (n:ℝ)^10 :=
    (show 4 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have paid : 4*(k:ℝ) ≤ q^2 := by
    rw [←p2]
    exact (mul_le_mul four top (by positivity) (by positivity)).trans (hn.power (by norm_num))
  have reach := fixed_routing hn t pos lev hg lo hi (lt_of_not_ge high).le (by omega) paid
  rw [←p13] at reach
  have small := lt_of_not_ge big
  rw [show (18:ℝ)/1000 = 5/1000+13/1000 by norm_num, rpow_add hn.pos, mul_assoc] at small
  have law := direct_local hn (by omega) (by omega) (mul_pos (rpow_pos_of_pos hn.pos _) pos)
    (by norm_num) (by norm_num) top reach small
  apply (final hS (by positivity) past lower law).trans
  rw [←mul_assoc, ←mul_assoc, ←rpow_add hn.pos, ←rpow_add hn.pos]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le

end Diameter250.Faster.Independent.LowFixed
end
