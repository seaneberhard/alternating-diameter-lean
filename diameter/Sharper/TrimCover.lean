import Improved.Cover

/-! A period cover with the auxiliary degree chosen independently of the
upper bound on powers. -/
noncomputable section
open Real Filter Finset Babai.Lengths
namespace Diameter250.Faster.Independent.TrimCover
open Diameter250.Cover

section
variable {n t H A a d N : ℕ}

private lemma cost (hn : Room n) (hH : Cut n H A)
    (price : (n:ℝ)^(1193/1000:ℝ)*t ≤ N) :
    2^(8*H)*4^(2*fee A)*t ≤ N := by
  have e : (fee A:ℝ) ≤ 428/1000*log (n:ℝ) := by
    have c : 100*(fee A:ℝ) ≤ 81*A+10^18 := by
      exact_mod_cast (show 100*fee A ≤ 81*A+10^18 by unfold fee; omega)
    linarith only [c,hH.top,hn.long]
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg t)) price
  have np := hn.pos
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_rpow np,show (4:ℝ)=2^2 by norm_num,log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg H),
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (fee A)),hH.hi,e,hn.plus]

private lemma serve (hn : Room n) (ht : Cover.Range n t) (hh : Cut n H A)
    (price : (n:ℝ)^(1193/1000:ℝ)*t ≤ N) (room : t ≤ N)
    (dp : 0 < d) (ds : d ≤ 2^(2*H)) (dv : CoversPowers H d)
    (ha : 0 < a) (hN : a ≤ t) :
    ∃ b ∈ moduli (d^4) H A t, 0 < b ∧ a ∣ b ∧ b ≤ N := by
  have cap := cost hn hh price
  have ap := hh.pos hn
  have qp : 0 < d^4 := by positivity
  have qs : d^4 ≤ 2^(8*H) := by
    apply (Nat.pow_le_pow_left ds 4).trans
    rw [←pow_mul,show 2*H*4=8*H by ring]
  obtain ⟨u,v,hu,hv,hs,hr,he⟩ := smooth_rough H ha
  have hlo : v ≤ t := (Nat.le_mul_of_pos_left v hu).trans (he.le.trans hN)
  by_cases hbad : ¬ u ∣ d^4
  · obtain ⟨p,hp,hp',hd⟩ := bad_dvd dv dp hu hs hbad
    have ht' : badPower H p ∣ a := he ▸ dvd_mul_of_dvd_left hd v
    have hl := bad_mem hh.big hp hp' ht' ha hN
    exact ⟨a,mem_insert_of_mem (mem_union_left _ (mem_union_left _ hl)),
      ha,dvd_rfl,hN.trans room⟩
  have hu' := not_not.mp hbad
  rw [←he]
  by_cases h1 : v=1
  · rw [h1,mul_one]
    exact ⟨_,mem_insert_self _ _,qp,hu',qs.trans
      ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 4^(2*fee A))).trans
        ((Nat.le_mul_of_pos_right _ ht.pos).trans cap))⟩
  by_cases h2 : v.Prime
  · have pa : 0 < 2*A := by positivity
    obtain ⟨bp,bd,bs⟩ := serve_batch pa h2 hlo
    have inS : d^4 * batch (2*A) t (slot (2*A) v) ∈ solo (d^4) A t :=
      mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (slot_small pa hv hlo)),rfl⟩
    refine ⟨_,mem_insert_of_mem (mem_union_left _ (mem_union_right _ inS)),
      Nat.mul_pos qp bp,mul_dvd_mul hu' bd,?_⟩
    apply le_trans _ cap
    rw [mul_assoc]
    exact Nat.mul_le_mul qs (bs.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (fee_twice A)) hlo))
  obtain ⟨p,q,z,hp,hq,hH,hpq,hz,hr',hz'⟩ := two_primes hv h1 h2 hr
  rw [←hz']
  have size := hz'.le.trans hlo
  have pq : p*q ≤ t := (Nat.le_mul_of_pos_right _ hz).trans size
  obtain ⟨pb,pd,ps⟩ := serve_batch ap hp ((Nat.le_mul_of_pos_right _ hq.pos).trans pq)
  obtain ⟨qb,qd,qs'⟩ := serve_batch ap hq ((Nat.le_mul_of_pos_left _ hp.pos).trans pq)
  have served := slot_case (Q:=d^4) hh.dyadic.pos ap hH hpq hz hr' size
  refine ⟨_,mem_insert_of_mem (mem_union_right _ served),?_,?_,?_⟩
  · exact Nat.mul_pos qp (Nat.mul_pos (Nat.mul_pos pb qb) hz)
  · exact mul_dvd_mul hu' (mul_dvd_mul (mul_dvd_mul pd qd) dvd_rfl)
  apply (Nat.mul_le_mul qs (Nat.mul_le_mul_right z (Nat.mul_le_mul ps qs'))).trans
  apply le_trans _ cap
  apply le_trans _ (Nat.mul_le_mul_left _ size)
  rw [show 2*fee A=fee A+fee A by omega,pow_add]
  exact le_of_eq (by ring)

end

theorem cover {v t N : ℕ} (hn : Room v) (e : Enough v) (ht : Cover.Range v t)
    (price : (v:ℝ)^(1193/1000:ℝ)*t ≤ N) (room : t ≤ N) :
    ∃ U : Finset ℕ, log (v:ℝ)^2*U.card ≤
      956/1000*t*log v + 359/100*t*(1+log (t:ℝ)) ∧
      (∀ b ∈ U, 0 < b ∧ b ≤ N) ∧
      ∀ a, 0 < a → a ≤ t → ∃ b ∈ U, a ∣ b := by
  obtain ⟨H,A,hh⟩ := cut_exists hn e
  obtain ⟨d,dp,ds,dv⟩ := cover_exists hh.dyadic
  refine ⟨(moduli (d^4) H A t).filter (fun b => 0 < b ∧ b ≤ N),?_,
    fun _ h => (mem_filter.mp h).2,?_⟩
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (sq_nonneg _)).trans
      (Cover.count hn ht hh _)
  · intro a ha ha'
    obtain ⟨b,hb,hb0,hb1,hb2⟩ := serve hn ht hh price room dp ds dv ha ha'
    exact ⟨b,mem_filter.mpr ⟨hb,hb0,hb2⟩,hb1⟩

lemma aux {a : ℝ} (lo : 975/1000 ≤ a) (hi : a ≤ 12/10) :
    ∀ᶠ n : ℕ in atTop, ∃ v : ℕ, Room v ∧ Cover.Enough v ∧
      a*log (n:ℝ) ≤ log (v:ℝ) ∧ log (v:ℝ) ≤ (a+1/100000)*log (n:ℝ) := by
  filter_upwards [eventually_room, eventually_log (2*exp (10^8)), eventually_log (2*10^60)]
    with n hn big large
  let v : ℕ := ⌈(n:ℝ)^a⌉₊
  have p := hn.pos
  have bounds : a ∈ Set.Icc (975/1000:ℝ) (12/10) := ⟨lo,hi⟩
  have k : 1 ≤ (n:ℝ)^a := one_le_rpow hn.one.le (by linarith only [bounds.1])
  have low : (n:ℝ)^a ≤ v := Nat.le_ceil _
  have top : (v:ℝ) ≤ 2*(n:ℝ)^a :=
    (Nat.ceil_lt_add_one (zero_le_one.trans k)).le.trans (by linarith only [k])
  have lv := log_le_log (rpow_pos_of_pos p a) low
  rw [log_rpow p] at lv
  have uv := log_le_log (zero_lt_one.trans_le (k.trans low)) top
  rw [log_mul (by norm_num) (by positivity), log_rpow p] at uv
  have half : log (n:ℝ)/2 ≤ log (v:ℝ) := by
    linarith only [lv,mul_le_mul_of_nonneg_right lo hn.plus.le,hn.plus]
  have hlarge : 10^60 ≤ log (v:ℝ) := by linarith only [half,large]
  have hv : 10000 ≤ v := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith only [hlarge, log_le_sub_one_of_pos (zero_lt_one.trans_le (k.trans low))]
  refine ⟨v,⟨⟨hv,by linarith only [hlarge]⟩,hlarge⟩,?_,lv,?_⟩
  · unfold Cover.Enough
    linarith only [half,big]
  linarith only [uv,log_two_lt_d9,hn.long]

end Diameter250.Faster.Independent.TrimCover
end
