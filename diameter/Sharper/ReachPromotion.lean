import QuickPromote

/-! Realise the prescribed cycles by reaching a single target tuple.
The only law used in the promotion step is the one at the current radius.
The power family and the forecast follow Improved.Powers and QuickPromote. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.Faster.Independent.ReachPromotion
open Diameter250.XIII

variable {n k M : ℕ} {S : Finset (A n)} {r : ℝ}

/-- Prescribe a permutation on at most k letters by using the first entries
of a k-tuple. The two spare letters allow either parity on those entries. -/
theorem realise {X : Type} [Fintype X] (hk : k+2 ≤ n)
    (reach : Reaches (ball S r) (Tuples n k)) (hc : Fintype.card X ≤ k)
    (f : Equiv.Perm X) :
    ∃ w ∈ ball S r, ∃ e : X ↪ Fin n, ∀ x, w.val (e x) = e (f x) := by
  let d := Fintype.equivFin X
  let p : Tuples n k := Fin.castLEEmb (by omega)
  let j := d.toEmbedding.trans (Fin.castLEEmb hc)
  let e := j.trans p
  let x := d.symm.toEmbedding.trans e
  let y := d.symm.toEmbedding.trans (f.toEmbedding.trans e)
  have tr : MulAction.IsPretransitive (A n) (Tuples n (Fintype.card X)) := transitive (by omega)
  obtain ⟨a,ha⟩ := @MulAction.exists_smul_eq (A n) (Tuples n (Fintype.card X)) _ tr x y
  obtain ⟨w,hw,he⟩ := reach p a
  refine ⟨w,hw,e,fun z => ?_⟩
  have eq := congrArg (fun t : Tuples n (Fintype.card X) => t (d z)) ha
  change a.val (e (d.symm (d z))) = e (f (d.symm (d z))) at eq
  rw [d.symm_apply_apply] at eq
  exact (show w.val (e z) = a.val (e z) from
    congrArg (fun t : Tuples n k => t (j z)) he).trans eq

theorem high_order (hk : k+2 ≤ n) (reach : Reaches (ball S r) (Tuples n k))
    (hM : 0 < M) (hc : (2*M)^2 ≤ k) :
    ∃ w ∈ ball S r, ∀ a : ℕ, 0 < a → w^a = 1 → 2^M ≤ a := by
  obtain ⟨w,hw,e,hx⟩ := realise hk reach ((rows_card _).trans hc) (rotate (2*M))
  refine ⟨w,hw,fun a ha he => (binom_lower M).trans (Nat.le_of_dvd ha ?_)⟩
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact choose_multiple (by omega) (fun _ => multiple_all hx he) (by omega)

theorem short_family (room : Room n) (hr : 0 ≤ r)
    (reach : Reaches (ball S r) (Tuples n (start n))) :
    ∃ (u : A n) (b m : ℕ), u ∈ ball S r ∧ Reduced u b ∧ Palette (u^b) (Cover.capN n/b) m ∧
      ShortPowers S ((n:ℝ)^(2001/1000:ℝ)*r) (u^b) (Cover.capN n/b) := by
  have hn : 0 < n := by have := room.size; omega
  obtain ⟨M,hM,hm,ht⟩ := order_parameter (K:=3) hn
    (by push_cast; linarith only [room.long]) (by norm_num)
  have cap : n^3 < 2^M := lt_of_le_of_lt (Nat.pow_le_pow_right hn (by decide)) ht
  obtain ⟨u,hu,ho⟩ := high_order (room.toLarge.room le_rfl) reach hM hm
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
    Reaches (ball S R) (Tuples n (start n)) →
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

end Diameter250.Faster.Independent.ReachPromotion
end
