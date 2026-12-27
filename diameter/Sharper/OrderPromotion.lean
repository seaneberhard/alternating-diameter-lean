import ReachPromotion

/-! A single word suffices for promotion. The tuple law at each later
step is still required, but the high-order witness can be much shorter. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.Faster.Independent.OrderPromotion
open Diameter250.XIII

variable {n : ℕ} {S : Finset (A n)} {r : ℝ}

def Witness (S : Finset (A n)) (r : ℝ) : Prop :=
  ∃ u ∈ ball S r, n^3 < orderOf u

lemma from_reach (room : Room n) (reach : Reaches (ball S r) (Tuples n (start n))) :
    Witness S r := by
  have hn : 0 < n := by have := room.size; omega
  obtain ⟨M,hM,hm,ht⟩ := order_parameter (K:=3) hn
    (by push_cast; linarith only [room.long]) (by norm_num)
  have cap : n^3 < 2^M := lt_of_le_of_lt (Nat.pow_le_pow_right hn (by decide)) ht
  obtain ⟨u,hu,ho⟩ := ReachPromotion.high_order (room.toLarge.room le_rfl) reach hM hm
  exact ⟨u,hu,cap.trans_le (ho _ (orderOf_pos u) (pow_orderOf_eq_one u))⟩

theorem short_family (room : Room n) (hr : 0 ≤ r)
    (initial : Witness S r) :
    ∃ (u : A n) (b m : ℕ), u ∈ ball S r ∧ Reduced u b ∧ Palette (u^b) (Cover.capN n/b) m ∧
      ShortPowers S ((n:ℝ)^(2001/1000:ℝ)*r) (u^b) (Cover.capN n/b) := by
  have hn : 0 < n := by have := room.size; omega
  obtain ⟨u,hu,cap⟩ := initial
  have ho (a : ℕ) (ha : 0 < a) (h : u^a = 1) : orderOf u ≤ a :=
    Nat.le_of_dvd ha (orderOf_dvd_of_pow_eq_one h)
  obtain ⟨b,g⟩ := balance room u
  have le (a : ℕ) (ha : a ≤ Cover.capN n/b) : b*a ≤ Cover.capN n := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le g.pos).mp ha
  have init : n ≤ Cover.capN n/b := by
    rw [Nat.le_div_iff_mul_le g.pos]
    exact (Nat.mul_le_mul_left n g.top).trans ((sq n).symm.le.trans (Cover.sq_le_cap hn))
  obtain ⟨m,f⟩ := palette_exists g.balance init hn (fun a ha ha' he =>
    (cap.trans_le (ho (b*a) (Nat.mul_pos g.pos ha) (by rwa [pow_mul]))).not_ge
      ((le a ha').trans (Cover.cap_le_cube hn)))
  refine ⟨u,b,m,hu,g,f,?_⟩
  intro a _ ha
  rw [← pow_mul]
  have cost := (Nat.le_floor_iff (by positivity : 0 ≤ (n:ℝ)^(2001/1000:ℝ))).mp (le a ha)
  exact ball_mono (mul_le_mul_of_nonneg_right cost hr) (mem_ball_pow hr hu)

def Promotes (n : ℕ) (R : ℝ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    Witness S R →
    ∀ {r : ℝ} {k : ℕ}, (n:ℝ)^(2001/1000:ℝ)*R ≤ r →
      start n ≤ k → Level S r k → Separated804 S (14*stage r 219) →
      volume S r < (n:ℝ)^(199/100000:ℝ) → Calm S r →
      Level S (142000*r) ⌊(1145/1000:ℝ)*k⌋₊

theorem promote : ∀ᶠ n : ℕ in atTop, ∀ {R : ℝ}, 0 ≤ R → Promotes n R := by
  filter_upwards [eventually_room, eventually_log (exp (10^8)), eventually_log ((2:ℝ)^30000)]
    with n hn en large
  intro R hR S _ initial r k paid hk lev sep small slow
  have hr : 0 ≤ r := (mul_nonneg (rpow_pos_of_pos hn.pos _).le hR).trans paid
  have tight : Tight S (14*stage r 219) := sep
  have nearby : Tight S (100*r) := tight.mono (stage_local hr)
  have sk : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ) :=
    (lev.size.trans small.le).trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  obtain ⟨u,b,m,hu,g,f,pw⟩ := short_family hn hR initial
  have powers : ShortPowers S r u (n^2) := by
    intro a _ ha
    have cap := ha.trans (Cover.sq_le_cap (by have := hn.size; omega))
    rw [Cover.capN, Nat.le_floor_iff (by positivity)] at cap
    exact ball_mono ((mul_le_mul_of_nonneg_right cap hR).trans paid) (mem_ball_pow hR hu)
  obtain ⟨d,peak,many⟩ := peak13 hn u
  have base := lev.restrict hk
  obtain ⟨fc⟩ := forecast_fast hn hr base.size (stage_record hr slow) peak many powers
    (fun D => long_list g f hn en hr (pw.mono paid) base tight slow D peak.pos peak.top)
    (divisor13 large peak.pos peak.top)
  exact narrow_upgrade hn hk sk hr many fc nearby lev

end Diameter250.Faster.Independent.OrderPromotion
end
