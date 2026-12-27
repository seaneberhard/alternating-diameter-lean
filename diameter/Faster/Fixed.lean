import Thirteen.Data
import Faster.ShortKernel
import Thirteen.Shrink
import Thirteen.Lift
import Thirteen.Account
import Faster.Mid
import Faster.Routes

/-!
# The exit from a word with many fixed points

Test volume at the full routing radius. On the small-volume branch the
local pair law costs at most q^3 in the original generators, leaving
q^10 for the recursive routing on at most q²/4 letters.
-/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster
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
    (low : volume S (q^13*r) ≤ q^2) :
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
  have test : D*((1000*log (n:ℝ))^2*r+4*r) ≤ q^13*r :=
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

private lemma fixed_width (hn : Room n) (t : Size n q) :
    ∃ k : ℕ, 1 ≤ k ∧ k+8 ≤ n ∧ 4*(k:ℝ) ≤ q^2 ∧
      (n:ℝ)^(199/100000:ℝ) ≤ 2*(k:ℝ) := by
  let k := ⌈(n:ℝ)^(199/100000:ℝ)⌉₊
  have unit : 1 ≤ (n:ℝ)^(199/100000:ℝ) := one_le_rpow hn.one.le (by norm_num)
  have low : (n:ℝ)^(199/100000:ℝ) ≤ k := Nat.le_ceil _
  have one : 1 ≤ k := Nat.one_le_cast (α:=ℝ) |>.mp (unit.trans low)
  have top : (k:ℝ) ≤ 2*(n:ℝ)^(199/100000:ℝ) :=
    (Nat.ceil_lt_add_one (zero_le_one.trans unit)).le.trans (by linarith only [unit])
  have poly : 8 ≤ log (n:ℝ)^10 :=
    (show 8 ≤ log (n:ℝ) by linarith only [hn.L]).trans
      (le_self_pow₀ (by linarith only [hn.L]) (by decide))
  have sqroot : (n:ℝ)^(2/1000:ℝ) = q^2 := by
    rw [← t.total, ← rpow_natCast_mul t.pos.le]
    norm_num
  have cap : 8 * (n:ℝ)^(199/100000:ℝ) ≤ q^2 := by
    rw [← sqroot]
    exact (mul_le_mul_of_nonneg_right poly (zero_le_one.trans unit)).trans
      (hn.power (by norm_num))
  have kq : 4*(k:ℝ) ≤ q^2 := by linarith only [top,cap]
  have qn : q^2 ≤ (n:ℝ) := by
    rw [← t.total]
    exact pow_le_pow_right₀ t.one (by decide)
  have many : (10000:ℝ) ≤ n := by exact_mod_cast hn.size
  have fit : (k:ℝ)+8 ≤ n := by linarith only [kq,qn,many]
  exact ⟨k,one,by exact_mod_cast fit,kq,by linarith only [low,unit]⟩

private lemma fixed_routing (hn : Room n) (t : Size n q) (hr : 0 < r)
    (lev : Level S r (start n)) (hg : g ∈ ball S ((1000*log (n:ℝ))^2*r))
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990)
    (low : volume S (q^13*r) ≤ q^2) :
    (n:ℝ)^(199/100000:ℝ) ≤ volume S (q^13*r) := by
  have qp := t.pos
  obtain ⟨B,F,h,x,d,reach⟩ := wide_data13 t hr.le (by positivity) lev hg lo hi
  have a := fixed_phase hn t hr d reach low
  obtain ⟨k,one,fit,kq,big⟩ := fixed_width hn t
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
  exact big.trans ((e.volume fit).trans (volume_le (ball_mono price)))

theorem fixed_exit : ∀ᶠ n : ℕ in atTop,
    ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
      ∀ {r : ℝ}, 1 ≤ r → Level S r (start n) → ¬XIII.Separated804 S r →
        diam S ≤ (n:ℝ)^(6768/1000:ℝ)*r := by
  filter_upwards [eventually_room,Diameter250.Faster.mid_exit] with n hn mid
  intro S hS r hr lev bad
  have pos := zero_lt_one.trans_le hr
  obtain ⟨q,t⟩ := size_of_large hn.toLarge
  rcases XIII.quick_middle t hS hr lev bad with done|⟨g,hg,lo,hi⟩
  · apply done.trans
    rw [← Real.rpow_natCast (n:ℝ) 6]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num)) pos.le
  have expand : r ≤ (n:ℝ)^(13/1000:ℝ)*r :=
    le_mul_of_one_le_left pos.le (one_le_rpow hn.one.le (by norm_num))
  have full : (n:ℝ)^(13/1000:ℝ) = q^13 := by
    rw [←t.total,←rpow_natCast_mul t.pos.le]
    norm_num
  have volumeBig : (n:ℝ)^(199/100000:ℝ) ≤ volume S (q^13*r) := by
    rcases le_total (volume S (q^13*r)) (q^2) with low | high
    · exact fixed_routing hn t pos lev hg lo hi low
    have second : (n:ℝ)^(2/1000:ℝ) = q^2 := by
      rw [←t.total,←rpow_natCast_mul t.pos.le]
      norm_num
    rw [←second] at high
    exact (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans high
  rw [←full] at volumeBig
  apply (mid hS (hr.trans expand) (lev.radius expand) volumeBig).trans
  rw [← mul_assoc,← rpow_add hn.pos]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num)) pos.le

end Diameter250.Faster
